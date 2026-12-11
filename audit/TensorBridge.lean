import Papers.arxiv_2609_05530.PropernessAndNine
import Separation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! `uniformProducts` supplies the distinctness hypothesis of the pinned Section 9
    tensor reduction. The only change of representation is from a list of cell
    squares to the finite product of the corresponding matrix-entry squares. -/
namespace EulerAudit
open Papers.arxiv_2609_05530

private theorem agrees (p : Cell) (t : ℤ) : sqEntry p t =
    entrySquareArray (quaternionRotation t 1 2 3) p.1 p.2 := by
  obtain ⟨r, c⟩ := p
  fin_cases r <;> fin_cases c <;>
    simp [sqEntry, entry, coeff, entrySquareArray_apply, quaternionRotation] <;> ring

/-- A proper integer Euler magic matrix exists at every order `3 ^ k` with `2 ≤ k`. -/
theorem uniformEuler {k : ℕ} (hk : 2 ≤ k) :
    ∃ (M : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M := by
  obtain ⟨ts, _, _, _, inj⟩ := uniformProducts k
  refine exists_proper_eulerMagic_three_pow_of_distinctProducts hk
    (fun i => quaternionRotation (ts i) 1 2 3)
    (fun i => ((ts i) ^ 2 + 1 ^ 2 + 2 ^ 2 + 3 ^ 2) ^ 2) (fun _ => ?_) ?_
  · exact isOrthogonalityFactor_quaternionRotation (.inr (.inl (by decide)))
  · intro p q h
    apply inj
    simpa only [product, List.prod_ofFn, agrees] using h

#print axioms Papers.arxiv_2609_05530.isOrthogonalityFactor_quaternionRotation
#print axioms Papers.arxiv_2609_05530.exists_proper_eulerMagic_three_pow_of_distinctProducts
-- Fail verification if the transitive axiom report changes at the pinned toolchain.
/-- info: 'EulerAudit.uniformEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EulerAudit.uniformEuler
end EulerAudit
