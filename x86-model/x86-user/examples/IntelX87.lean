-- SPDX-License-Identifier: Apache-2.0
import X86.Proofs.Instances
import X86User.Exec.PlainHost

/-! Replay the masked Intel recordings in softfpu's tests/data/x87-transcendentals.bin.
See x86/docs/CLAIM.md for the data source and command. -/

open X86 X86.Insn X86.User

private def ops : Array X87Numeric :=
  #[.trigonometric .fsin, .trigonometric .fcos, .trigonometric .fsincos,
    .trigonometric .fptan, .f2xm1, .fyl2x, .fyl2xp1, .fpatan]

/-- Use the chip behaviour for undefined condition codes and out-of-domain operands. -/
private def finish : Prog Regs → Option X87
  | .ret r => some r.x87
  | .ask (.choice d) k => finish (k ((Vendor.intel.profile d).pick false))
  | _ => none

-- The little-endian record layout is documented in softfpu's tests/transcendental.rs.
private def replay (data : ByteArray) (offset : Nat) : IO Unit := do
  let read := fun (start size : Nat) =>
    (List.range size).foldr (fun j acc => 256 * acc + data[offset + start + j]!.toNat) 0
  let id := read 0 4
  let some op := ops[read 4 1]? | throw (.userError s!"Unknown instruction in record {id}")
  let x := Bits.ofNat 80 (read 9 10)
  let y := Bits.ofNat 80 (read 19 10)
  let initial := { X87.initial with
    control := X87Control.ofBits (Bits.ofNat 16 (0x37F + 1024 * read 5 1))
    status := X87Status.ofBits (Bits.ofNat 16 (read 6 1))
    inUse := Table.ofFn fun r => r.toNat < 2
    reg := (X87.initial.reg.set 0 x).set 1 y }
  let action := X87Instr.exec (.numeric 0 op)
  let some f := finish (Sem.run action (plainCpu .manual 0) { (default : Regs) with x87 := initial })
    | throw (.userError s!"Unexpected request or exit in record {id}")
  let check := fun (what : String) (ok : Bool) => unless ok do
    throw (.userError s!"Record {id} ({repr op}) differs in {what}")
  -- DE is absent from the recording. The other exception flags include earlier sticky bits.
  check "exception flags" (f.statusWord.toNat &&& 0x3D == read 7 1)
  check "C1" (f.status.c1 == (read 8 1 &&& 1 != 0))
  if let .trigonometric _ := op then
    check "C2" (f.status.c2 == (read 8 1 &&& 2 != 0))
    if f.status.c2 then
      -- No result was pushed. The result slots need not contain the original operand.
      check "range rejection" (f.status.top == 0 && f.holds st0 && f.st st0 == x)
      return
  let pushes := op == .trigonometric .fsincos || op == .trigonometric .fptan
  let pops := op == .fpatan || op == .fyl2x || op == .fyl2xp1
  check "stack position" (f.status.top == if pushes then 7 else if pops then 1 else 0)
  let first := if pushes then st1 else st0
  check "first result" (f.holds first && (f.st first).toNat == read 29 10)
  if op == .trigonometric .fsincos then
    check "cosine" (f.holds st0 && (f.st st0).toNat == read 39 10)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "Expected the path to x87-transcendentals.bin")
  let data ← IO.FS.readBinFile file
  unless data.size == 45610 * 49 do throw (.userError "Expected 45,610 records of 49 bytes")
  for i in [:45610] do replay data (i * 49)
  IO.println "All 45,610 Intel x87 records matched."
