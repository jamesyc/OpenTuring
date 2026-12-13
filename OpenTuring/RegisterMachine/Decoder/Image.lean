module
public import OpenTuring.RegisterMachine.Decoder
public import OpenTuring.RegisterMachine.Decoder.Tagged
public import OpenTuring.Verification.Interval

@[expose] public section
namespace OpenTuring.RegisterMachine.DecoderChecks
variable {R : Type} {n : Nat} {Q : Type u} {Payload : Type v} [DecidableEq Q]
    (d : DecoderChecks R (Fin n) Q Payload)
    (image : Fin n → Option (Instruction R (Fin n))) (live : Fin n → Bool)

/-- Validate the raw instruction before checking its physical site. Out-of-range
indices and malformed instructions fail even when the label is inactive. -/
def checkImageSite (i : Nat) : Bool :=
  if h : i < n then
    match image ⟨i,h⟩ with
    | some instruction => d.checkLiveSite (fun _ => instruction) live ⟨i,h⟩
    | none => false
  else false

theorem checkLiveSite_of_image (valid : ∀ p, (image p).isSome)
    (sites : Verification.Interval (d.checkImageSite image live) 0 n) (p : Fin n) :
    d.checkLiveSite (Tagged.program image valid) live p = true := by
  simpa only [checkImageSite, p.isLt, ↓reduceDIte, Fin.eta, checkLiveSite,
    Tagged.instruction_eq image valid p] using sites p.val (Nat.zero_le _) p.isLt

end OpenTuring.RegisterMachine.DecoderChecks
