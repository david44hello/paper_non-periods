-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# C03: Exact Three-Tier Period Classification in `K^alg` (Finite & Arbitrary Collections)

Proves the three-tier classification deductions of Theorem 1 and Theorem 4.3:
1. Finite collections (assuming `OrbitDescentData k env d A`):
   `Frac(P) ∩ K^alg = K`, `P[1/π] ∩ K^alg = k[t, t⁻¹, (A_i)]`, and `P ∩ K^alg = k[t, (A_i)]`.
2. Arbitrary (possibly infinite) collections: unconditional finite-support compactness
   extension from all finite subcollections to arbitrary index sets `I`.
-/

@[expose] public section

open scoped BigOperators

namespace NonPeriods

lemma tPi_ne_zero : tPi ≠ 0 := by
  unfold tPi
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma mem_algClosureInC_of_mem {K : Subfield ℂ} {z : ℂ} (hz : z ∈ K) :
    z ∈ algClosureInC K := by
  change IsAlgebraic K z
  have : z = algebraMap K ℂ ⟨z, hz⟩ := rfl
  rw [this]
  exact isAlgebraic_algebraMap _

private lemma exists_tPi_pow_mul_mem_P {k : Subfield ℂ} (env : PeriodEnv k)
    {z : ℂ} (hz : z ∈ env.P_ext) : ∃ N : ℕ, tPi ^ N * z ∈ env.P := by
  have hz' : z ∈ Algebra.adjoin k (insert tPi⁻¹ (env.P : Set ℂ)) := by
    have := env.P_ext_eq
    exact Set.ext_iff.mp this z |>.mp hz
  refine Algebra.adjoin_induction (p := fun x _ => ∃ N : ℕ, tPi ^ N * x ∈ env.P)
    ?_ ?_ ?_ ?_ hz'
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxP
    · refine ⟨1, ?_⟩
      simp [tPi_ne_zero]
    · exact ⟨0, by simpa using hxP⟩
  · intro c
    exact ⟨0, by simp [env.P.algebraMap_mem c]⟩
  · intro x y _ _ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨N₁ + N₂, ?_⟩
    have hrewrite : tPi ^ (N₁ + N₂) * (x + y) =
        tPi ^ N₂ * (tPi ^ N₁ * x) + tPi ^ N₁ * (tPi ^ N₂ * y) := by
      rw [pow_add]
      ring
    rw [hrewrite]
    exact env.P.add_mem (env.P.mul_mem (env.P.pow_mem env.tPi_mem_P N₂) h₁)
      (env.P.mul_mem (env.P.pow_mem env.tPi_mem_P N₁) h₂)
  · intro x y _ _ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨N₁ + N₂, ?_⟩
    have hrewrite : tPi ^ (N₁ + N₂) * (x * y) = (tPi ^ N₁ * x) * (tPi ^ N₂ * y) := by
      rw [pow_add]
      ring
    rw [hrewrite]
    exact env.P.mul_mem h₁ h₂

private lemma modularRing_le_modularExtRing (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ) :
    modularRing k A ≤ modularExtRing k A := by
  refine Algebra.adjoin_mono ?_
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hA
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr hA

private lemma modularExtRing_le_modularField (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ) :
    (modularExtRing k A : Set ℂ) ⊆ (modularField k A : Set ℂ) := by
  have hle : modularExtRing k A ≤ (modularField k A).toSubalgebra := by
    refine Algebra.adjoin_le ?_
    intro x hx
    rcases hx with (rfl | rfl) | hA
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
    · exact (modularField k A).inv_mem
        (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hA)
  exact fun x hx => hle hx

private lemma exists_finset_mem_modularRing (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ)
    {z : ℂ} (hz : z ∈ modularRing k A) :
    ∃ s : Finset I, z ∈ modularRing k (fun i : s => A i.1) := by
  refine Algebra.adjoin_induction
    (p := fun x _ => ∃ s : Finset I, x ∈ modularRing k (fun i : s => A i.1))
    ?_ ?_ ?_ ?_ hz
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, p, q, rfl⟩
    · exact ⟨∅, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    · refine ⟨{i}, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ?_)⟩
      exact ⟨⟨i, Finset.mem_singleton_self i⟩, p, q, rfl⟩
  · intro c
    exact ⟨∅, (modularRing k _).algebraMap_mem c⟩
  · intro x y _ _ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
    classical
    refine ⟨s₁ ∪ s₂, (modularRing k _).add_mem ?_ ?_⟩
    · refine Algebra.adjoin_mono ?_ h₁
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | ⟨i, p, q, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨⟨i.1, Finset.mem_union_left s₂ i.2⟩, p, q, rfl⟩
    · refine Algebra.adjoin_mono ?_ h₂
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | ⟨i, p, q, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨⟨i.1, Finset.mem_union_right s₁ i.2⟩, p, q, rfl⟩
  · intro x y _ _ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
    classical
    refine ⟨s₁ ∪ s₂, (modularRing k _).mul_mem ?_ ?_⟩
    · refine Algebra.adjoin_mono ?_ h₁
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | ⟨i, p, q, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨⟨i.1, Finset.mem_union_left s₂ i.2⟩, p, q, rfl⟩
    · refine Algebra.adjoin_mono ?_ h₂
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | ⟨i, p, q, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨⟨i.1, Finset.mem_union_right s₁ i.2⟩, p, q, rfl⟩

private lemma exists_finset_mem_modularExtRing (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ)
    {z : ℂ} (hz : z ∈ modularExtRing k A) :
    ∃ s : Finset I, z ∈ modularExtRing k (fun i : s => A i.1) := by
  refine Algebra.adjoin_induction
    (p := fun x _ => ∃ s : Finset I, x ∈ modularExtRing k (fun i : s => A i.1))
    ?_ ?_ ?_ ?_ hz
  · intro x hx
    rcases hx with (rfl | rfl) | ⟨i, p, q, rfl⟩
    · exact ⟨∅, Algebra.subset_adjoin (Or.inl (Or.inl rfl))⟩
    · exact ⟨∅, Algebra.subset_adjoin (Or.inl (Or.inr rfl))⟩
    · refine ⟨{i}, Algebra.subset_adjoin (Or.inr ?_)⟩
      exact ⟨⟨i, Finset.mem_singleton_self i⟩, p, q, rfl⟩
  · intro c
    exact ⟨∅, (modularExtRing k _).algebraMap_mem c⟩
  · intro x y _ _ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
    classical
    refine ⟨s₁ ∪ s₂, (modularExtRing k _).add_mem ?_ ?_⟩
    · refine Algebra.adjoin_mono ?_ h₁
      intro u hu
      rcases hu with h0 | ⟨i, p, q, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨⟨i.1, Finset.mem_union_left s₂ i.2⟩, p, q, rfl⟩
    · refine Algebra.adjoin_mono ?_ h₂
      intro u hu
      rcases hu with h0 | ⟨i, p, q, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨⟨i.1, Finset.mem_union_right s₁ i.2⟩, p, q, rfl⟩
  · intro x y _ _ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
    classical
    refine ⟨s₁ ∪ s₂, (modularExtRing k _).mul_mem ?_ ?_⟩
    · refine Algebra.adjoin_mono ?_ h₁
      intro u hu
      rcases hu with h0 | ⟨i, p, q, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨⟨i.1, Finset.mem_union_left s₂ i.2⟩, p, q, rfl⟩
    · refine Algebra.adjoin_mono ?_ h₂
      intro u hu
      rcases hu with h0 | ⟨i, p, q, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨⟨i.1, Finset.mem_union_right s₁ i.2⟩, p, q, rfl⟩

private lemma modularField_mono_finset (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ)
    {s₁ s₂ : Finset I} (h : s₁ ⊆ s₂) :
    modularField k (fun i : s₁ => A i.1) ≤ modularField k (fun i : s₂ => A i.1) := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, p, q, rfl⟩
  · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  · exact IntermediateField.subset_adjoin k _
      (Set.mem_insert_of_mem _ ⟨⟨i.1, h i.2⟩, p, q, rfl⟩)

private lemma modularField_le_full (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ)
    (s : Finset I) :
    modularField k (fun i : s => A i.1) ≤ modularField k A := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, p, q, rfl⟩
  · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i.1, p, q, rfl⟩)

private lemma modularRing_le_full (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ)
    (s : Finset I) :
    modularRing k (fun i : s => A i.1) ≤ modularRing k A := by
  refine Algebra.adjoin_mono ?_
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, p, q, rfl⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨i.1, p, q, rfl⟩

private lemma modularExtRing_le_full (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ)
    (s : Finset I) :
    modularExtRing k (fun i : s => A i.1) ≤ modularExtRing k A := by
  refine Algebra.adjoin_mono ?_
  intro x hx
  rcases hx with h0 | ⟨i, p, q, rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨i.1, p, q, rfl⟩

private lemma exists_finset_mem_modularField (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ)
    {z : ℂ} (hz : z ∈ modularField k A) :
    ∃ s : Finset I, z ∈ modularField k (fun i : s => A i.1) := by
  classical
  let U : IntermediateField k ℂ :=
    { carrier := { x : ℂ | ∃ s : Finset I, x ∈ modularField k (fun i : s => A i.1) }
      mul_mem' := fun {a b} ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ =>
        ⟨s₁ ∪ s₂, (modularField k _).mul_mem
          (modularField_mono_finset k A Finset.subset_union_left h₁)
          (modularField_mono_finset k A Finset.subset_union_right h₂)⟩
      one_mem' := ⟨∅, (modularField k _).one_mem⟩
      add_mem' := fun {a b} ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ =>
        ⟨s₁ ∪ s₂, (modularField k _).add_mem
          (modularField_mono_finset k A Finset.subset_union_left h₁)
          (modularField_mono_finset k A Finset.subset_union_right h₂)⟩
      zero_mem' := ⟨∅, (modularField k _).zero_mem⟩
      inv_mem' := fun {a} ⟨s, hs⟩ => ⟨s, (modularField k _).inv_mem hs⟩
      algebraMap_mem' := fun c => ⟨∅, (modularField k _).algebraMap_mem c⟩ }
  have hle : modularField k A ≤ U := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, p, q, rfl⟩
    · exact ⟨∅, IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)⟩
    · refine ⟨{i}, IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ?_)⟩
      exact ⟨⟨i, Finset.mem_singleton_self i⟩, p, q, rfl⟩
  exact hle hz

private lemma exists_finset_algClosure (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ)
    {z : ℂ} (hz : z ∈ algClosureInC (modularField k A).toSubfield) :
    ∃ s : Finset I, z ∈ algClosureInC (modularField k (fun i : s => A i.1)).toSubfield := by
  classical
  rcases hz with ⟨p, hp0, hpz⟩
  have hcoeff : ∀ n ∈ p.support, ∃ s : Finset I,
      (p.coeff n : ℂ) ∈ modularField k (fun i : s => A i.1) := fun n _ =>
    exists_finset_mem_modularField k A (p.coeff n).2
  choose sf hsf using hcoeff
  let S : Finset I := p.support.attach.biUnion (fun n => sf n.1 n.2)
  have hS_coeff : ∀ n : ℕ, (p.coeff n : ℂ) ∈ modularField k (fun i : S => A i.1) := by
    intro n
    by_cases hn : n ∈ p.support
    · have hsub : sf n hn ⊆ S :=
        Finset.subset_biUnion_of_mem (fun m : { x // x ∈ p.support } => sf m.1 m.2)
          (Finset.mem_attach _ ⟨n, hn⟩)
      exact modularField_mono_finset k A hsub (hsf n hn)
    · have hc0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [hc0]
      exact (modularField k _).zero_mem
  let q : Polynomial (modularField k (fun i : S => A i.1)).toSubfield :=
    ∑ n ∈ p.support, Polynomial.monomial n ⟨(p.coeff n : ℂ), hS_coeff n⟩
  have hq_coeff : ∀ n : ℕ, (q.coeff n : ℂ) = (p.coeff n : ℂ) := by
    intro n
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [hbn]
      · intro hnot; exact (hnot hn).elim
    · rw [Finset.sum_eq_zero]
      · have hc0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        simp [hc0]
      · intro b hb
        have hbn : b ≠ n := fun h => hn (h ▸ hb)
        simp [hbn]
  have hq0 : q ≠ 0 := by
    intro hq
    apply hp0
    ext n
    have h1 := hq_coeff n
    rw [hq, Polynomial.coeff_zero] at h1
    simpa using h1.symm
  have hqz : Polynomial.aeval z q = 0 := by
    have heval : Polynomial.aeval z q = Polynomial.aeval z p := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
      have hq_aeval : Polynomial.aeval z q =
          ∑ n ∈ p.support, (p.coeff n : ℂ) * z ^ n := by
        simp only [q, map_sum, Polynomial.aeval_monomial]
        rfl
      rw [hq_aeval]
      have hsum : ∑ n ∈ p.support, (p.coeff n : ℂ) * z ^ n =
          ∑ n ∈ Finset.range p.natDegree.succ, (p.coeff n : ℂ) * z ^ n := by
        refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp n hn))) ?_
        intro n _ hnot
        have hc0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hnot
        simp [hc0]
      exact hsum
    rw [heval, hpz]
  exact ⟨S, q, hq0, hqz⟩

private lemma algClosure_mono_sub {K₁ K₂ : Subfield ℂ} (h : K₁ ≤ K₂) {z : ℂ}
    (hz : z ∈ algClosureInC K₁) : z ∈ algClosureInC K₂ := by
  rcases hz with ⟨p, hp0, hpz⟩
  let ι : K₁ →+* K₂ := Subfield.inclusion h
  refine ⟨p.map ι, Polynomial.map_ne_zero hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap K₂ ℂ).comp ι = algebraMap K₁ ℂ := rfl
  rw [hcomp]
  exact hpz

theorem c03_three_tier_period_classification_proved :
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (r : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ),
      OrbitDescentData k env d A →
      ((env.FracP : Set ℂ) ∩ algClosureInC (modularField k A).toSubfield =
        (modularField k A : Set ℂ)) ∧
      ((env.P_ext : Set ℂ) ∩ algClosureInC (modularField k A).toSubfield =
        (modularExtRing k A : Set ℂ)) ∧
      ((env.P : Set ℂ) ∩ algClosureInC (modularField k A).toSubfield =
        (modularRing k A : Set ℂ))) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (I : Type*) (A : I → Mat2 ℂ),
      (∀ s : Finset I,
        ((env.FracP : Set ℂ) ∩ algClosureInC (modularField k (fun i : s => A i.1)).toSubfield =
          (modularField k (fun i : s => A i.1) : Set ℂ)) ∧
        ((env.P_ext : Set ℂ) ∩ algClosureInC (modularField k (fun i : s => A i.1)).toSubfield =
          (modularExtRing k (fun i : s => A i.1) : Set ℂ)) ∧
        ((env.P : Set ℂ) ∩ algClosureInC (modularField k (fun i : s => A i.1)).toSubfield =
          (modularRing k (fun i : s => A i.1) : Set ℂ))) →
      ((env.FracP : Set ℂ) ∩ algClosureInC (modularField k A).toSubfield =
        (modularField k A : Set ℂ)) ∧
      ((env.P_ext : Set ℂ) ∩ algClosureInC (modularField k A).toSubfield =
        (modularExtRing k A : Set ℂ)) ∧
      ((env.P : Set ℂ) ∩ algClosureInC (modularField k A).toSubfield =
        (modularRing k A : Set ℂ))) := by
  constructor
  · intro k env r d A od
    have hP_sub_Pext : (env.P : Set ℂ) ⊆ (env.P_ext : Set ℂ) := by
      intro x hx
      rw [env.P_ext_eq]
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
    have htPi_inv_Pext : tPi⁻¹ ∈ env.P_ext := by
      change tPi⁻¹ ∈ (env.P_ext : Set ℂ)
      rw [env.P_ext_eq]
      exact Algebra.subset_adjoin (Set.mem_insert _ _)
    have hP_sub_FracP : (env.P : Set ℂ) ⊆ (env.FracP : Set ℂ) := by
      intro x hx
      rw [env.FracP_eq]
      exact IntermediateField.subset_adjoin k _ hx
    have hRing_le_P : modularRing k A ≤ env.P := by
      refine Algebra.adjoin_le ?_
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, p, q, rfl⟩
      · exact env.tPi_mem_P
      · exact od.entries_mem_P i p q
    have hExt_le_Pext : modularExtRing k A ≤ env.P_ext := by
      refine Algebra.adjoin_le ?_
      intro x hx
      rcases hx with (rfl | rfl) | ⟨i, p, q, rfl⟩
      · exact hP_sub_Pext env.tPi_mem_P
      · exact htPi_inv_Pext
      · exact hP_sub_Pext (od.entries_mem_P i p q)
    have hField_le_FracP : modularField k A ≤ env.FracP := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, p, q, rfl⟩
      · exact hP_sub_FracP env.tPi_mem_P
      · exact hP_sub_FracP (od.entries_mem_P i p q)
    refine ⟨?_, ?_, ?_⟩
    · ext z
      refine ⟨fun ⟨hzF, hzA⟩ => od.frac_descent hzF hzA,
        fun hzK => ⟨hField_le_FracP hzK, mem_algClosureInC_of_mem hzK⟩⟩
    · ext z
      constructor
      · rintro ⟨hzExt, hzA⟩
        rcases exists_tPi_pow_mul_mem_P env hzExt with ⟨N, hN⟩
        have htK : tPi ^ N ∈ (modularField k A).toSubfield :=
          (modularField k A).toSubfield.pow_mem
            (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)) N
        have hmulA : tPi ^ N * z ∈ algClosureInC (modularField k A).toSubfield :=
          IsAlgebraic.mul (mem_algClosureInC_of_mem htK) hzA
        have hmulExt : tPi ^ N * z ∈ modularExtRing k A := od.regular_descent hN hmulA
        have htinv : tPi⁻¹ ^ N ∈ modularExtRing k A :=
          (modularExtRing k A).pow_mem (Algebra.subset_adjoin (Or.inl (Or.inr rfl))) N
        have hz_eq : z = tPi⁻¹ ^ N * (tPi ^ N * z) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ tPi_ne_zero, one_pow, one_mul]
        rw [hz_eq]
        exact (modularExtRing k A).mul_mem htinv hmulExt
      · intro hz
        exact ⟨hExt_le_Pext hz, mem_algClosureInC_of_mem (modularExtRing_le_modularField k A hz)⟩
    · ext z
      constructor
      · rintro ⟨hzP, hzA⟩
        have hzExt : z ∈ modularExtRing k A := od.regular_descent hzP hzA
        have hb : ∀ w ∈ od.pw.occurring z, 0 ≤ w.b := by
          intro w hw
          have hw0 : w.b ∈ IrrepWeights d w :=
            ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
          exact (od.pw.weight_lower_bound hzExt hzP (le_refl _) w hw w.b hw0).1
        exact (od.pw.effective_of_nonneg_b hzExt hb).2.1
      · intro hz
        exact ⟨hRing_le_P hz,
          mem_algClosureInC_of_mem
            (modularExtRing_le_modularField k A (modularRing_le_modularExtRing k A hz))⟩
  · intro k env I A hfin
    refine ⟨?_, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨hzF, hzA⟩
        rcases exists_finset_algClosure k A hzA with ⟨s, hsA⟩
        have hzKs : z ∈ modularField k (fun i : s => A i.1) := by
          have := (hfin s).1
          exact (Set.ext_iff.mp this z).mp ⟨hzF, hsA⟩
        exact modularField_le_full k A s hzKs
      · intro hzK
        rcases exists_finset_mem_modularField k A hzK with ⟨s, hs⟩
        have hpair := (Set.ext_iff.mp (hfin s).1 z).mpr hs
        exact ⟨hpair.1, algClosure_mono_sub (modularField_le_full k A s) hpair.2⟩
    · ext z
      constructor
      · rintro ⟨hzExt, hzA⟩
        rcases exists_finset_algClosure k A hzA with ⟨s, hsA⟩
        have hzRs : z ∈ modularExtRing k (fun i : s => A i.1) :=
          (Set.ext_iff.mp (hfin s).2.1 z).mp ⟨hzExt, hsA⟩
        exact modularExtRing_le_full k A s hzRs
      · intro hzR
        rcases exists_finset_mem_modularExtRing k A hzR with ⟨s, hs⟩
        have hpair := (Set.ext_iff.mp (hfin s).2.1 z).mpr hs
        exact ⟨hpair.1, algClosure_mono_sub (modularField_le_full k A s) hpair.2⟩
    · ext z
      constructor
      · rintro ⟨hzP, hzA⟩
        rcases exists_finset_algClosure k A hzA with ⟨s, hsA⟩
        have hzRs : z ∈ modularRing k (fun i : s => A i.1) :=
          (Set.ext_iff.mp (hfin s).2.2 z).mp ⟨hzP, hsA⟩
        exact modularRing_le_full k A s hzRs
      · intro hzR
        rcases exists_finset_mem_modularRing k A hzR with ⟨s, hs⟩
        have hpair := (Set.ext_iff.mp (hfin s).2.2 z).mpr hs
        exact ⟨hpair.1, algClosure_mono_sub (modularField_le_full k A s) hpair.2⟩

end NonPeriods

end
