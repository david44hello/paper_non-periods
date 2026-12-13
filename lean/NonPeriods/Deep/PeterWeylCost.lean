-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Deep.PeterWeylPolynomial

@[expose] public section
noncomputable section
namespace NonPeriods.CoordH


/-- A polynomial expression of weighted degree at most the indicated bound.
Constants cost zero. The Tate generator costs one. Entries of the i-th block
cost d i. Adding expressions takes a common bound and multiplying adds bounds. -/
inductive PolyCost (k : Subfield ℂ) {r : ℕ} (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ) :
    ℂ → ℕ → Prop
  | scalar (c : k) : PolyCost k d A (c : ℂ) 0
  | tate : PolyCost k d A tPi 1
  | entry (i : Fin r) (p q : Fin 2) : PolyCost k d A (A i p q) (d i)
  | add {x y : ℂ} {n : ℕ} : PolyCost k d A x n → PolyCost k d A y n → PolyCost k d A (x+y) n
  | mul {x y : ℂ} {m n : ℕ} : PolyCost k d A x m → PolyCost k d A y n → PolyCost k d A (x*y) (m+n)
  | mono {x : ℂ} {m n : ℕ} : PolyCost k d A x m → m ≤ n → PolyCost k d A x n

variable {r : ℕ} {d : Fin r → ℕ} {k : Subfield ℂ} {A : Fin r → Mat2 ℂ}
  {occurring : ℂ → Finset (PWWeight r)}

namespace PolyCost

theorem zero (n : ℕ) : PolyCost k d A 0 n := by
  simpa using (scalar (k := k) (d := d) (A := A) 0).mono (Nat.zero_le n)

theorem smul {x : ℂ} {n : ℕ} (hx : PolyCost k d A x n) (c : k) : PolyCost k d A (c • x) n := by
  have h := (scalar c).mul hx
  rw [zero_add] at h
  exact h

theorem pow {x : ℂ} {n : ℕ} (hx : PolyCost k d A x n) (m : ℕ) :
    PolyCost k d A (x ^ m) (m * n) := by
  induction m with
  | zero => simpa using (scalar (k := k) (d := d) (A := A) 1)
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

theorem prod {ι : Type*} (s : Finset ι) (x : ι → ℂ) (n : ι → ℕ)
    (h : ∀ i, PolyCost k d A (x i) (n i)) :
    PolyCost k d A (∏ i ∈ s, x i) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (scalar (k := k) (d := d) (A := A) 1)
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi]; exact (h i).mul ih

theorem sum {ι : Type*} (s : Finset ι) (x : ι → ℂ) {n : ℕ}
    (h : ∀ i ∈ s, PolyCost k d A (x i) n) : PolyCost k d A (∑ i ∈ s, x i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem in_ring {z : ℂ} {n : ℕ} (hz : PolyCost k d A z n) : z ∈ modularRing k A := by
  induction hz with
  | scalar c => exact (modularRing k A).algebraMap_mem c
  | tate => exact Algebra.subset_adjoin (Set.mem_insert _ _)
  | entry i p q => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i,p,q,rfl⟩)
  | add _ _ h1 h2 => exact (modularRing k A).add_mem h1 h2
  | mul _ _ h1 h2 => exact (modularRing k A).mul_mem h1 h2
  | mono _ _ h => exact h

theorem of_coeff (h : ∀ i, (A i).det = tPi ^ d i)
    {w : PWWeight r} (hw : 0 ≤ w.b) {f : CoordH k d} (hf : f ∈ coefficientSpace k d w) :
    PolyCost k d A (periodEval k d A h f) (DWeight d w).toNat := by
  have hm (i : Fin r) (u v : Fin 2 → k) :
      PolyCost k d A (periodEval k d A h (matrixCoeff k d i u v)) (d i) := by
    simp only [matrixCoeff, map_smul, map_add, periodEval_block]
    exact ((((entry i 0 0).smul (v 0)).add ((entry i 0 1).smul (v 1))).smul (u 0)).add
      ((((entry i 1 0).smul (v 0)).add ((entry i 1 1).smul (v 1))).smul (u 1))
  have ht : PolyCost k d A (tPi ^ w.b) w.b.toNat := by
    simpa only [mul_one, ← zpow_natCast, Int.toNat_of_nonneg hw] using
      (tate (k := k) (d := d) (A := A)).pow w.b.toNat
  have he : (DWeight d w).toNat = w.b.toNat + ∑ i, w.a i * d i := by
    have hh : DWeight d w = ((w.b.toNat + ∑ i, w.a i * d i : ℕ) : ℤ) := by
      unfold DWeight
      push_cast
      rw [Int.toNat_of_nonneg hw]
    rw [hh, Int.toNat_natCast]
  rw [he]
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨uv, rfl⟩ := hf
    rw [map_mul, periodEval_tate, map_prod]
    apply ht.mul
    apply prod
    intro i
    rw [map_pow]
    exact (hm i _ _).pow _
  | zero => rw [map_zero]; exact zero _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul c x _ hx => rw [map_smul]; exact hx.smul c

end PolyCost

/-- The finite Peter–Weyl expansion provides a polynomial of cost bounded by
the maximum occurring weight. No realization by volumes is used here. -/
theorem PeterWeylRule.polyCost_attained (pw : PeterWeylRule k d A occurring)
    (h : ∀ i, (A i).det = tPi ^ d i) {z : ℂ} (hz : z ∈ modularRing k A)
    (hb : ∀ w ∈ occurring z, 0 ≤ w.b) (hne : (occurring z).Nonempty) :
    PolyCost k d A z ((occurring z).sup' hne (DWeight d)).toNat := by
  have hle : modularRing k A ≤ modularExtRing k A := by
    apply Algebra.adjoin_mono
    rintro x (rfl | hx)
    · exact Or.inl (Set.mem_insert _ _)
    · exact Or.inr hx
  obtain ⟨f, hf⟩ := pw.expansion h (hle hz)
  have ht := PolyCost.sum (k := k) (d := d) (A := A) (occurring z)
    (fun w => periodEval k d A h (f w)) (n := ((occurring z).sup' hne (DWeight d)).toNat)
    (fun w hw => (PolyCost.of_coeff h (hb w hw) (f w).property).mono
      (Int.toNat_le_toNat (Finset.le_sup' (DWeight d) hw)))
  rwa [hf] at ht

end NonPeriods.CoordH
