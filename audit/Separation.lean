import Std

/-! The collision step for the row-major entries of R(t,1,2,3).
    No matrix or polynomial library is needed: the values at 2 and 3 are
    recovered from the value at t by reduction modulo t-2 and t-3. -/
namespace EulerAudit

abbrev Cell := Fin 3 × Fin 3

/-- Coefficients of t², t, 1 respectively. -/
def coeff : Cell → Int × Int × Int
  | (0, 0) => (1, 0, -12)
  | (0, 1) => (0, -6, 4)
  | (0, 2) => (0, 4, 6)
  | (1, 0) => (0, 6, 4)
  | (1, 1) => (1, 0, -6)
  | (1, 2) => (0, -2, 12)
  | (2, 0) => (0, -4, 6)
  | (2, 1) => (0, 2, 12)
  | (2, 2) => (1, 0, 4)

def entry (i : Cell) (t : Int) : Int :=
  (coeff i).1 * t ^ 2 + (coeff i).2.1 * t + (coeff i).2.2

def sqEntry (i : Cell) (t : Int) := (entry i t) ^ 2

private theorem probes : ∀ i j : Cell,
    sqEntry i 2 * sqEntry j 3 = sqEntry j 2 * sqEntry i 3 → i = j := by
  have cert : ∀ r c u v : Fin 3,
      sqEntry (r,c) 2 * sqEntry (u,v) 3 = sqEntry (u,v) 2 * sqEntry (r,c) 3 →
        (r,c) = (u,v) := by decide
  exact fun (r,c) (u,v) => cert r c u v

private theorem probeBounds : ∀ i : Cell, ∀ s : Int, s = 2 ∨ s = 3 →
    0 < sqEntry i s ∧ sqEntry i s ≤ 484 := by
  have h : ∀ r c : Fin 3, (0 < sqEntry (r,c) 2 ∧ sqEntry (r,c) 2 ≤ 484) ∧
      (0 < sqEntry (r,c) 3 ∧ sqEntry (r,c) 3 ≤ 484) := by decide
  intro i s hs
  rcases hs with rfl | rfl
  · exact (h i.1 i.2).1
  · exact (h i.1 i.2).2

private theorem probeResidue (a t s : Int) (i : Cell) :
    (a * sqEntry i t) % (t - s) = (a * sqEntry i s) % (t - s) := by
  let q := (coeff i).1 * (t + s) + (coeff i).2.1
  have h : entry i t - entry i s = (t - s) * q := by unfold entry q; grind
  have e : a * sqEntry i t = a * sqEntry i s + (t - s) * (a * q * (entry i t + entry i s)) := by
    unfold sqEntry
    calc
      _ = a * (entry i s) ^ 2 + a * (entry i t - entry i s) * (entry i t + entry i s) := by grind
      _ = _ := by rw [h]; grind
  rw [e, Int.add_mul_emod_self_left]

private theorem small {B : Int} (w : Int) (hw : 0 < w) (hwB : w ≤ B)
    (c : Cell) (s : Int) (hs : s = 2 ∨ s = 3) :
    (w * sqEntry c (1000 * B + 1)) % (1000 * B + 1 - s) = w * sqEntry c s := by
  rw [probeResidue]
  obtain ⟨hp, h484⟩ := probeBounds c s hs
  apply Int.emod_eq_of_lt (Int.mul_nonneg (by omega) (by omega))
  have h₁ := Int.mul_le_mul_of_nonneg_left h484 (Int.le_of_lt hw)
  omega

/-- At the README's parameter every positive weight ≤ B and its cell can
    both be recovered from the weighted square. Includes equal-cell cases. -/
theorem separate {B a b : Int} (ha : 0 < a) (haB : a ≤ B) (hb : 0 < b) (hbB : b ≤ B)
    (i j : Cell) (h : a * sqEntry i (1000 * B + 1) = b * sqEntry j (1000 * B + 1)) :
    a = b ∧ i = j := by
  let t := 1000 * B + 1
  change a * sqEntry i t = b * sqEntry j t at h
  have atProbe (s : Int) (hs : s = 2 ∨ s = 3) : a * sqEntry i s = b * sqEntry j s := by
    rw [← small a ha haB i s hs, ← small b hb hbB j s hs]
    exact congrArg (fun v : Int => v % (t - s)) h
  have h₂ := atProbe 2 (Or.inl rfl)
  have h₃ := atProbe 3 (Or.inr rfl)
  have hij : i = j := by
    apply probes
    apply (Int.mul_eq_mul_left_iff (Int.ne_of_gt ha)).mp
    calc
      _ = (a * sqEntry i 2) * sqEntry j 3 := by grind
      _ = (b * sqEntry j 3) * sqEntry j 2 := by rw [h₂]; grind
      _ = _ := by rw [← h₃]; grind
  subst j
  exact ⟨(Int.mul_eq_mul_right_iff (Int.ne_of_gt (probeBounds i 2 (Or.inl rfl)).1)).mp h₂, rfl⟩

private theorem positive {B : Int} (hB : 1 ≤ B) (i : Cell) : 0 < sqEntry i (1000 * B + 1) := by
  have h := small 1 (by decide) hB i 2 (Or.inl rfl)
  rw [Int.one_mul, Int.one_mul] at h
  have hp := (probeBounds i 2 (Or.inl rfl)).1
  have hn := Int.sq_nonneg (entry i (1000 * B + 1))
  change 0 ≤ sqEntry i (1000 * B + 1) at hn
  by_cases he : sqEntry i (1000 * B + 1) = 0
  · rw [he, Int.zero_emod] at h
    omega
  · omega

/-- A finite upper bound needs only the nine new squares, not the old products. -/
private theorem boundedCells (f : Cell → Int) : ∃ U, ∀ i, f i ≤ U := by
  let rows := List.ofFn (fun r : Fin 3 => List.ofFn (fun c : Fin 3 => f (r,c)))
  refine ⟨(1 :: rows.flatten).max (by simp), fun (r,c) => ?_⟩
  apply List.le_max_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨r, rfl⟩, List.mem_ofFn.mpr ⟨c, rfl⟩⟩

def product {k : Nat} (ts : Fin k → Int) (p : Fin k → Cell) :=
  (List.ofFn fun i => sqEntry (p i) (ts i)).prod

/-- Distinct indexed products at every length, before invoking any matrix theorem. -/
theorem uniformProducts (k : Nat) : ∃ (ts : Fin k → Int) (B : Int),
    1 ≤ B ∧ (∀ p, 0 < product ts p ∧ product ts p ≤ B) ∧ Function.Injective (product ts) := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, 1, by decide, fun p => ?_, fun {p q} _ => funext (fun i => i.elim0)⟩
    simp [product]
  | succ k ih =>
    obtain ⟨ts, B, hB, bounds, inj⟩ := ih
    let t := 1000 * B + 1
    obtain ⟨U, hu⟩ := boundedCells (fun i => sqEntry i t)
    have hu₁ : 1 ≤ U := Int.le_trans (positive hB (0,0)) (hu (0,0))
    let ts' : Fin (k + 1) → Int := Fin.cases t ts
    have split (p : Fin (k + 1) → Cell) : product ts' p =
        product ts (fun i => p i.succ) * sqEntry (p 0) t := by
      simp [ts', product, List.ofFn_succ, Int.mul_comm]
    refine ⟨ts', B * U, ?_, ?_, ?_⟩
    · exact Int.mul_pos hB hu₁
    · intro p
      rw [split]
      obtain ⟨hpos, hle⟩ := bounds (fun i => p i.succ)
      have hp := positive hB (p 0)
      exact ⟨Int.mul_pos hpos hp, Int.le_trans (Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hp))
        (Int.mul_le_mul_of_nonneg_left (hu (p 0)) (by omega))⟩
    · intro p q h
      rw [split, split] at h
      obtain ⟨hp, hpB⟩ := bounds (fun i => p i.succ)
      obtain ⟨hq, hqB⟩ := bounds (fun i => q i.succ)
      obtain ⟨htail, hhead⟩ := separate hp hpB hq hqB (p 0) (q 0) h
      exact funext (Fin.cases hhead (fun i => congrFun (inj htail) i))

#print axioms separate
#print axioms uniformProducts
end EulerAudit
