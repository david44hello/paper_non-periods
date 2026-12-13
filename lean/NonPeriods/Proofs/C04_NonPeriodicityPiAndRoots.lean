-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import NonPeriods.Proofs.C03_ThreeTierClassification
public import NonPeriods.Proofs.C05_PeterWeylWanDegree
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# C04: Non-Periodicity of `1/π`, `π^{u/v}`, `√π`, `1/(1+π)`, and Exact Volume `π^n`

Proves Corollary 4.4 in three clearly separated parts:
1. Unconditional pure-Mathlib transcendence, valuation (`Polynomial.rootMultiplicity 0`),
   and Laurent-unit exclusions for any transcendental `x` over `k`.
2. Unconditional pure-Mathlib measure-theoretic proof that the explicit compact
   semialgebraic region `piPowRegion n ⊂ ℝ^{n+1}` is compact and has exact Lebesgue
   measure `ENNReal.ofReal (Real.pi ^ n)`.
3. Corollary 4.4 deduction inside `PeriodEnv k` under `Complex.I ∈ k`,
   `Transcendental k (Real.pi : ℂ)`, and `OrbitDescentData` at `r = 0`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace NonPeriods

/-! ## Part 1: Unconditional Algebraic Exclusions for Any Transcendental `x` over `k` -/

private lemma transcendental_aeval_injective {k : Subfield ℂ} {x : ℂ}
    (hx : Transcendental k x) : Function.Injective (Polynomial.aeval (R := k) x) := by
  intro p q hpq
  by_contra hne
  apply hx
  refine ⟨p - q, sub_ne_zero.mpr hne, ?_⟩
  simp [hpq]

private lemma transcendental_ne_zero {k : Subfield ℂ} {x : ℂ}
    (hx : Transcendental k x) : x ≠ 0 := by
  intro hx0
  apply hx
  rw [hx0]
  exact isAlgebraic_zero

private lemma transcendental_one_add_ne_zero {k : Subfield ℂ} {x : ℂ}
    (hx : Transcendental k x) : 1 + x ≠ 0 := by
  intro h0
  apply hx
  have hx1 : x = algebraMap k ℂ (-1 : k) := by
    change x = (-1 : ℂ)
    linear_combination h0
  rw [hx1]
  exact isAlgebraic_algebraMap (-1 : k)

private lemma exists_pow_mul_mem_adjoin_single {k : Subfield ℂ} {x y : ℂ} (hx0 : x ≠ 0)
    (hy : y ∈ Algebra.adjoin k ({x, x⁻¹} : Set ℂ)) :
    ∃ N : ℕ, x ^ N * y ∈ Algebra.adjoin k ({x} : Set ℂ) := by
  refine Algebra.adjoin_induction
    (p := fun z _ => ∃ N : ℕ, x ^ N * z ∈ Algebra.adjoin k ({x} : Set ℂ))
    ?_ ?_ ?_ ?_ hy
  · intro z hz
    rcases hz with rfl | rfl
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Set.mem_singleton _)⟩
    · refine ⟨1, ?_⟩
      simp [hx0]
  · intro c
    exact ⟨0, by simp [(Algebra.adjoin k ({x} : Set ℂ)).algebraMap_mem c]⟩
  · intro a b _ _ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨N₁ + N₂, ?_⟩
    have hrew : x ^ (N₁ + N₂) * (a + b) = x ^ N₂ * (x ^ N₁ * a) + x ^ N₁ * (x ^ N₂ * b) := by
      rw [pow_add]; ring
    rw [hrew]
    have hxA : x ∈ Algebra.adjoin k ({x} : Set ℂ) := Algebra.subset_adjoin (Set.mem_singleton x)
    exact (Algebra.adjoin k _).add_mem
      ((Algebra.adjoin k _).mul_mem ((Algebra.adjoin k _).pow_mem hxA N₂) h₁)
      ((Algebra.adjoin k _).mul_mem ((Algebra.adjoin k _).pow_mem hxA N₁) h₂)
  · intro a b _ _ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨N₁ + N₂, ?_⟩
    have hrew : x ^ (N₁ + N₂) * (a * b) = (x ^ N₁ * a) * (x ^ N₂ * b) := by
      rw [pow_add]; ring
    rw [hrew]
    exact (Algebra.adjoin k _).mul_mem h₁ h₂

private lemma mem_intermediateField_adjoin_single_iff {k : Subfield ℂ} {x z : ℂ}
    (hx : Transcendental k x) (hz : z ∈ IntermediateField.adjoin k ({x} : Set ℂ)) :
    ∃ a b : Polynomial k, b ≠ 0 ∧ z = Polynomial.aeval x a / Polynomial.aeval x b := by
  have hinj := transcendental_aeval_injective hx
  have haeval_ne : ∀ b : Polynomial k, b ≠ 0 → Polynomial.aeval x b ≠ 0 := by
    intro b hb h0
    apply hb
    exact hinj (by simpa using h0)
  let U : IntermediateField k ℂ :=
    { carrier := { w | ∃ a b : Polynomial k, b ≠ 0 ∧ w = Polynomial.aeval x a / Polynomial.aeval x b }
      mul_mem' := fun {u v} ⟨a₁, b₁, hb₁, hu⟩ ⟨a₂, b₂, hb₂, hv⟩ =>
        ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          rw [hu, hv, map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := fun {u v} ⟨a₁, b₁, hb₁, hu⟩ ⟨a₂, b₂, hb₂, hv⟩ =>
        ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          rw [hu, hv, div_add_div _ _ (haeval_ne b₁ hb₁) (haeval_ne b₂ hb₂)]
          simp only [map_add, map_mul]
          ring⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := fun {u} ⟨a, b, hb, hu⟩ => by
        by_cases ha : a = 0
        · exact ⟨0, 1, one_ne_zero, by simp [hu, ha]⟩
        · exact ⟨b, a, ha, by rw [hu, inv_div]⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin k ({x} : Set ℂ) ≤ U := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  exact hle hz

private lemma rootMultiplicity_pow_eq {k : Type*} [Field k] (p : Polynomial k) (hp : p ≠ 0) :
    ∀ v : ℕ, (p ^ v).rootMultiplicity 0 = v * p.rootMultiplicity 0
  | 0 => by simp
  | v + 1 => by
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero v hp) hp),
      rootMultiplicity_pow_eq p hp v, Nat.succ_mul]

private lemma algebraic_exclusions_of_transcendental {k : Subfield ℂ} {x : ℂ}
    (hx : Transcendental k x) :
    (∀ n : ℕ, 1 ≤ n → x⁻¹ ^ n ∉ Algebra.adjoin k ({x} : Set ℂ)) ∧
    ((1 + x)⁻¹ ∉ Algebra.adjoin k ({x, x⁻¹} : Set ℂ)) ∧
    (∀ (u : ℤ) (v : ℕ), 2 ≤ v → ¬ ((v : ℤ) ∣ u) →
      ∀ z : ℂ, z ^ v = x ^ u → z ∉ IntermediateField.adjoin k ({x} : Set ℂ)) := by
  have hx0 : x ≠ 0 := transcendental_ne_zero hx
  have hinj := transcendental_aeval_injective hx
  refine ⟨?_, ?_, ?_⟩
  · intro n hn hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    rcases hmem with ⟨p, hp⟩
    have hp' : Polynomial.aeval x p = x⁻¹ ^ n := hp
    have heq : Polynomial.aeval x (Polynomial.X ^ n * p - 1) = 0 := by
      simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, map_one, hp']
      rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow, sub_self]
    have hp0 : Polynomial.X ^ n * p - 1 = 0 := hinj (by simpa using heq)
    have heval := congrArg (Polynomial.eval (0 : k)) hp0
    have h0n : (0 : k) ^ n = 0 := zero_pow (by omega)
    simp [h0n] at heval
  · intro hmem
    rcases exists_pow_mul_mem_adjoin_single hx0 hmem with ⟨N, hN⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hN
    rcases hN with ⟨p, hp⟩
    have hp' : Polynomial.aeval x p = x ^ N * (1 + x)⁻¹ := hp
    have h1x : 1 + x ≠ 0 := transcendental_one_add_ne_zero hx
    have heq : Polynomial.aeval x ((1 + Polynomial.X) * p - Polynomial.X ^ N) = 0 := by
      simp only [map_sub, map_mul, map_add, map_one, map_pow, Polynomial.aeval_X, hp']
      have : (1 + x) * (x ^ N * (1 + x)⁻¹) = x ^ N := by
        rw [mul_left_comm, mul_inv_cancel₀ h1x, mul_one]
      rw [this, sub_self]
    have hp0 : (1 + Polynomial.X) * p - Polynomial.X ^ N = 0 := hinj (by simpa using heq)
    have heval := congrArg (Polynomial.eval (-1 : k)) hp0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero,
      add_neg_cancel, zero_mul, zero_sub, neg_eq_zero] at heval
    have hpow_ne : ((-1 : k) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
    exact hpow_ne heval
  · intro u v hv hndiv z hzv hmem
    rcases mem_intermediateField_adjoin_single_iff hx hmem with ⟨a, b, hb0, rfl⟩
    have haeval_b : Polynomial.aeval x b ≠ 0 := fun h0 => hb0 (hinj (by simpa using h0))
    have ha0 : a ≠ 0 := by
      intro ha
      have hz0 : (Polynomial.aeval x a / Polynomial.aeval x b) ^ v = 0 := by
        simp [ha, zero_pow (by omega : v ≠ 0)]
      rw [hz0] at hzv
      exact zpow_ne_zero u hx0 hzv.symm
    have hpow_a : a ^ v ≠ 0 := pow_ne_zero v ha0
    have hpow_b : b ^ v ≠ 0 := pow_ne_zero v hb0
    rcases le_or_gt (0 : ℤ) u with hu | hu
    · set m : ℕ := u.toNat
      have hm_eq : (m : ℤ) = u := Int.toNat_of_nonneg hu
      have hxu : x ^ u = x ^ m := by rw [← hm_eq, zpow_natCast]
      rw [hxu, div_pow] at hzv
      have hmul : (Polynomial.aeval x a) ^ v = x ^ m * (Polynomial.aeval x b) ^ v :=
        (div_eq_iff (pow_ne_zero v haeval_b)).mp hzv
      have hpoly : a ^ v = Polynomial.X ^ m * b ^ v := by
        apply hinj
        simp only [map_mul, map_pow, Polynomial.aeval_X]
        exact hmul
      have hrm := congrArg (Polynomial.rootMultiplicity (0 : k)) hpoly
      have hX0 : (Polynomial.X : Polynomial k) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
      have hrmX : ((Polynomial.X : Polynomial k) ^ m).rootMultiplicity 0 = m := by
        have : (Polynomial.X : Polynomial k) = Polynomial.X - Polynomial.C 0 := by simp
        rw [this, Polynomial.rootMultiplicity_X_sub_C_pow]
      rw [rootMultiplicity_pow_eq a ha0 v,
        Polynomial.rootMultiplicity_mul (mul_ne_zero hX0 hpow_b),
        hrmX,
        rootMultiplicity_pow_eq b hb0 v] at hrm
      apply hndiv
      refine ⟨(a.rootMultiplicity 0 : ℤ) - (b.rootMultiplicity 0 : ℤ), ?_⟩
      have hrmZ : (v : ℤ) * (a.rootMultiplicity 0 : ℤ) =
          (m : ℤ) + (v : ℤ) * (b.rootMultiplicity 0 : ℤ) := by exact_mod_cast hrm
      linarith
    · set m : ℕ := (-u).toNat
      have hm_eq : -(m : ℤ) = u := by omega
      have hxu : x ^ u = (x ^ m)⁻¹ := by rw [← hm_eq, zpow_neg, zpow_natCast]
      rw [hxu, div_pow] at hzv
      have hxm0 : x ^ m ≠ 0 := pow_ne_zero m hx0
      have hmul : x ^ m * (Polynomial.aeval x a) ^ v = (Polynomial.aeval x b) ^ v := by
        have h1 := (div_eq_iff (pow_ne_zero v haeval_b)).mp hzv
        calc x ^ m * (Polynomial.aeval x a) ^ v
            = x ^ m * ((x ^ m)⁻¹ * (Polynomial.aeval x b) ^ v) := by rw [h1]
          _ = (x ^ m * (x ^ m)⁻¹) * (Polynomial.aeval x b) ^ v := (mul_assoc _ _ _).symm
          _ = (Polynomial.aeval x b) ^ v := by rw [mul_inv_cancel₀ hxm0, one_mul]
      have hpoly : Polynomial.X ^ m * a ^ v = b ^ v := by
        apply hinj
        simp only [map_mul, map_pow, Polynomial.aeval_X]
        exact hmul
      have hrm := congrArg (Polynomial.rootMultiplicity (0 : k)) hpoly
      have hX0 : (Polynomial.X : Polynomial k) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
      have hrmX : ((Polynomial.X : Polynomial k) ^ m).rootMultiplicity 0 = m := by
        have : (Polynomial.X : Polynomial k) = Polynomial.X - Polynomial.C 0 := by simp
        rw [this, Polynomial.rootMultiplicity_X_sub_C_pow]
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hX0 hpow_a),
        hrmX,
        rootMultiplicity_pow_eq a ha0 v,
        rootMultiplicity_pow_eq b hb0 v] at hrm
      apply hndiv
      refine ⟨(a.rootMultiplicity 0 : ℤ) - (b.rootMultiplicity 0 : ℤ), ?_⟩
      have hrmZ : (m : ℤ) + (v : ℤ) * (a.rootMultiplicity 0 : ℤ) =
          (v : ℤ) * (b.rootMultiplicity 0 : ℤ) := by exact_mod_cast hrm
      linarith

/-! ## Part 2: Unconditional Compactness and Exact Lebesgue Measure of `piPowRegion n` -/

private lemma continuous_piPowFn (n : ℕ) :
    Continuous (fun u : Fin n → ℝ => ∏ j : Fin n, (4 : ℝ) / (1 + (u j) ^ 2)) := by
  refine continuous_finsetProd _ fun j _ => ?_
  refine continuous_const.div ?_ (fun u => by positivity)
  exact continuous_const.add ((continuous_apply j).pow 2)

private lemma isCompact_piPowRegion (n : ℕ) : IsCompact (piPowRegion n) := by
  let box : Set ((Fin n → ℝ) × ℝ) :=
    (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) ×ˢ Set.Icc (0 : ℝ) ((4 : ℝ) ^ n)
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hsub : piPowRegion n ⊆ box := by
    rintro ⟨u, y⟩ ⟨hu, hy0, hyf⟩
    refine ⟨fun j _ => hu j, hy0, le_trans hyf ?_⟩
    have hprod : ∏ j : Fin n, (4 : ℝ) / (1 + (u j) ^ 2) ≤ ∏ _j : Fin n, (4 : ℝ) := by
      have hgen : ∀ s : Finset (Fin n),
          ∏ j ∈ s, (4 : ℝ) / (1 + (u j) ^ 2) ≤ ∏ _j ∈ s, (4 : ℝ) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          have h1 : (1 : ℝ) ≤ 1 + (u a) ^ 2 := by nlinarith
          have ha_le : (4 : ℝ) / (1 + (u a) ^ 2) ≤ 4 := div_le_self (by norm_num) h1
          exact mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
      exact hgen Finset.univ
    simpa using hprod
  have hclosed : IsClosed (piPowRegion n) := by
    have h1 : IsClosed { p : (Fin n → ℝ) × ℝ | p.1 ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) } :=
      (isClosed_set_pi fun _ _ => isClosed_Icc).preimage continuous_fst
    have h2 : IsClosed { p : (Fin n → ℝ) × ℝ | (0 : ℝ) ≤ p.2 } :=
      isClosed_le continuous_const continuous_snd
    have h3 : IsClosed { p : (Fin n → ℝ) × ℝ | p.2 ≤ ∏ j : Fin n, (4 : ℝ) / (1 + (p.1 j) ^ 2) } :=
      isClosed_le continuous_snd ((continuous_piPowFn n).comp continuous_fst)
    have heq : piPowRegion n =
        { p : (Fin n → ℝ) × ℝ | p.1 ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) } ∩
        ({ p : (Fin n → ℝ) × ℝ | (0 : ℝ) ≤ p.2 } ∩
         { p : (Fin n → ℝ) × ℝ | p.2 ≤ ∏ j : Fin n, (4 : ℝ) / (1 + (p.1 j) ^ 2) }) := by
      ext ⟨u, y⟩
      simp only [piPowRegion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        forall_true_left]
    rw [heq]
    exact h1.inter (h2.inter h3)
  exact hbox.of_isClosed_subset hclosed hsub

private lemma lintegral_fin_prod (g : ℝ → ENNReal) (hg : Measurable g) :
    ∀ n : ℕ, (∫⁻ u : Fin n → ℝ, ∏ j : Fin n, g (u j)) = (∫⁻ x : ℝ, g x) ^ n
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, pow_zero, one_mul]
    rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ : Fin 0 => (Set.univ : Set ℝ)) by
      ext _; simp]
    simp [volume_pi]
  | n + 1 => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hf : Measurable (fun u : Fin (n + 1) → ℝ => ∏ j : Fin (n + 1), g (u j)) :=
      Finset.measurable_prod _ fun j _ => hg.comp (measurable_pi_apply j)
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    have hprod_eq : ∀ p : ℝ × (Fin n → ℝ),
        (∏ j : Fin (n + 1), g (e p j)) = g p.1 * ∏ j : Fin n, g (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hprod_eq]
    have hfn : Measurable (fun u : Fin n → ℝ => ∏ j : Fin n, g (u j)) :=
      Finset.measurable_prod _ fun j _ => hg.comp (measurable_pi_apply j)
    rw [lintegral_prod_mul hg.aemeasurable hfn.aemeasurable, lintegral_fin_prod g hg n, pow_succ']

private lemma lintegral_Icc_four_div_one_add_sq :
    (∫⁻ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (4 / (1 + t ^ 2))) x) =
      ENNReal.ofReal Real.pi := by
  rw [lintegral_indicator measurableSet_Icc]
  have hcont : ContinuousOn (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  have hint : IntegrableOn (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) (Set.Icc 0 1) volume :=
    hcont.integrableOn_Icc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) :=
    Filter.Eventually.of_forall (fun t => by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hrew : (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) = (fun t : ℝ => (4 : ℝ) * (1 + t ^ 2)⁻¹) := by
    ext t; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_inv_one_add_sq,
    Real.arctan_one, Real.arctan_zero]
  ring

private lemma volume_piPowRegion (n : ℕ) :
    MeasureTheory.volume (piPowRegion n) = ENNReal.ofReal (Real.pi ^ n) := by
  have hmeas : MeasurableSet (piPowRegion n) := (isCompact_piPowRegion n).isClosed.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  let g : ℝ → ENNReal :=
    (Set.Icc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (4 / (1 + t ^ 2)))
  have hg : Measurable g :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_const.add (measurable_id.pow_const 2)))).indicator
      measurableSet_Icc
  have hslice : ∀ u : Fin n → ℝ,
      volume (Prod.mk u ⁻¹' piPowRegion n) = ∏ j : Fin n, g (u j) := by
    intro u
    by_cases hu : ∀ j : Fin n, u j ∈ Set.Icc (0 : ℝ) 1
    · have hpre : Prod.mk u ⁻¹' piPowRegion n =
          Set.Icc (0 : ℝ) (∏ j : Fin n, (4 : ℝ) / (1 + (u j) ^ 2)) := by
        ext y
        exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
      rw [hpre, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [g, hu j]
    · have hpre : Prod.mk u ⁻¹' piPowRegion n = ∅ := by
        ext y
        simp only [Set.mem_preimage, piPowRegion, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        exact fun h => hu h.1
      rw [hpre, measure_empty]
      push Not at hu
      rcases hu with ⟨j₀, hj₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g, hj₀])
  simp_rw [hslice]
  rw [lintegral_fin_prod g hg n, lintegral_Icc_four_div_one_add_sq,
    ENNReal.ofReal_pow Real.pi_pos.le]

/-! ## Part 3: Full Corollary 4.4 Assembly -/

theorem c04_non_periodicity_pi_roots_and_volume_proved :
    (∀ (k : Subfield ℂ) (x : ℂ), Transcendental k x →
      (∀ n : ℕ, 1 ≤ n → x⁻¹ ^ n ∉ Algebra.adjoin k ({x} : Set ℂ)) ∧
      ((1 + x)⁻¹ ∉ Algebra.adjoin k ({x, x⁻¹} : Set ℂ)) ∧
      (∀ (u : ℤ) (v : ℕ), 2 ≤ v → ¬ ((v : ℤ) ∣ u) →
        ∀ z : ℂ, z ^ v = x ^ u → z ∉ IntermediateField.adjoin k ({x} : Set ℂ))) ∧
    (∀ n : ℕ, IsCompact (piPowRegion n) ∧
      MeasureTheory.volume (piPowRegion n) = ENNReal.ofReal (Real.pi ^ n)) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k),
      Complex.I ∈ k → Transcendental k (Real.pi : ℂ) →
      OrbitDescentData k env Fin.elim0 Fin.elim0 →
      ((Real.pi : ℂ)⁻¹ ∉ env.P) ∧
      (∀ n : ℕ, 1 ≤ n → (Real.pi : ℂ)⁻¹ ^ n ∉ env.P) ∧
      ((1 + (Real.pi : ℂ))⁻¹ ∉ env.P_ext) ∧
      (∀ (u : ℤ) (v : ℕ), 2 ≤ v → ¬ ((v : ℤ) ∣ u) →
        ∀ z : ℂ, z ^ v = (Real.pi : ℂ) ^ u → z ∉ env.FracP) ∧
      (((Real.sqrt Real.pi : ℝ) : ℂ) ∉ env.FracP) ∧
      (∀ n : ℕ, env.degWan ((Real.pi : ℂ) ^ n) = n + 1)) := by
  refine ⟨fun k x hx => algebraic_exclusions_of_transcendental hx,
    fun n => ⟨isCompact_piPowRegion n, volume_piPowRegion n⟩, ?_⟩
  intro k env hI hpi od
  have h2_mem : (2 : ℂ) ∈ k := by
    have h := k.add_mem k.one_mem k.one_mem
    rwa [one_add_one_eq_two] at h
  have h2I_mem : (2 : ℂ) * Complex.I ∈ k := k.mul_mem h2_mem hI
  have h2I_ne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h2I_inv_mem : ((2 : ℂ) * Complex.I)⁻¹ ∈ k := k.inv_mem h2I_mem
  have hpi_eq_tPi : (Real.pi : ℂ) = ((2 : ℂ) * Complex.I)⁻¹ * tPi := by
    unfold tPi
    field_simp [Complex.I_ne_zero]
  have htPi_eq_pi : tPi = ((2 : ℂ) * Complex.I) * (Real.pi : ℂ) := by
    unfold tPi
    ring
  have hmat0 : matEntries (Fin.elim0 : Fin 0 → Mat2 ℂ) = ∅ := by
    ext z
    simp [matEntries]
  have hRing_eq : modularRing k (Fin.elim0 : Fin 0 → Mat2 ℂ) =
      Algebra.adjoin k ({(Real.pi : ℂ)} : Set ℂ) := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      intro x hx
      rw [hmat0] at hx
      simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx
      rw [hx, htPi_eq_pi]
      exact (Algebra.adjoin k _).mul_mem ((Algebra.adjoin k _).algebraMap_mem ⟨_, h2I_mem⟩)
        (Algebra.subset_adjoin (Set.mem_singleton _))
    · refine Algebra.adjoin_le ?_
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, hpi_eq_tPi]
      exact (modularRing k _).mul_mem ((modularRing k _).algebraMap_mem ⟨_, h2I_inv_mem⟩)
        (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hExt_eq : modularExtRing k (Fin.elim0 : Fin 0 → Mat2 ℂ) =
      Algebra.adjoin k ({(Real.pi : ℂ), (Real.pi : ℂ)⁻¹} : Set ℂ) := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      intro x hx
      rw [hmat0, Set.union_empty] at hx
      rcases hx with rfl | rfl
      · rw [htPi_eq_pi]
        exact (Algebra.adjoin k _).mul_mem ((Algebra.adjoin k _).algebraMap_mem ⟨_, h2I_mem⟩)
          (Algebra.subset_adjoin (Or.inl rfl))
      · have hinv : tPi⁻¹ = ((2 : ℂ) * Complex.I)⁻¹ * (Real.pi : ℂ)⁻¹ := by
          rw [htPi_eq_pi, mul_inv]
        rw [hinv]
        exact (Algebra.adjoin k _).mul_mem ((Algebra.adjoin k _).algebraMap_mem ⟨_, h2I_inv_mem⟩)
          (Algebra.subset_adjoin (Or.inr rfl))
    · refine Algebra.adjoin_le ?_
      intro x hx
      rcases hx with rfl | rfl
      · rw [hpi_eq_tPi]
        exact (modularExtRing k _).mul_mem ((modularExtRing k _).algebraMap_mem ⟨_, h2I_inv_mem⟩)
          (Algebra.subset_adjoin (Or.inl (Or.inl rfl)))
      · have hinv : (Real.pi : ℂ)⁻¹ = ((2 : ℂ) * Complex.I) * tPi⁻¹ := by
          rw [htPi_eq_pi, mul_inv]
          field_simp [h2I_ne]
        rw [hinv]
        exact (modularExtRing k _).mul_mem ((modularExtRing k _).algebraMap_mem ⟨_, h2I_mem⟩)
          (Algebra.subset_adjoin (Or.inl (Or.inr rfl)))
  have hField_eq : modularField k (Fin.elim0 : Fin 0 → Mat2 ℂ) =
      IntermediateField.adjoin k ({(Real.pi : ℂ)} : Set ℂ) := by
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      intro x hx
      rw [hmat0] at hx
      simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx
      rw [hx, htPi_eq_pi]
      exact (IntermediateField.adjoin k _).mul_mem
        ((IntermediateField.adjoin k _).algebraMap_mem ⟨_, h2I_mem⟩)
        (IntermediateField.subset_adjoin k _ (Set.mem_singleton _))
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, hpi_eq_tPi]
      exact (modularField k _).mul_mem ((modularField k _).algebraMap_mem ⟨_, h2I_inv_mem⟩)
        (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
  have htiers := c03_three_tier_period_classification_proved.{0}.1 k env 0 Fin.elim0 Fin.elim0 od
  have hexcl := algebraic_exclusions_of_transcendental hpi
  have hpi_mem_K : (Real.pi : ℂ) ∈ modularField k (Fin.elim0 : Fin 0 → Mat2 ℂ) := by
    rw [hField_eq]
    exact IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  have hnot_pow : ∀ n : ℕ, 1 ≤ n → (Real.pi : ℂ)⁻¹ ^ n ∉ env.P := by
    intro n hn hmem
    have hK : (Real.pi : ℂ)⁻¹ ^ n ∈ modularField k (Fin.elim0 : Fin 0 → Mat2 ℂ) :=
      (modularField k _).pow_mem ((modularField k _).inv_mem hpi_mem_K) n
    have halg : (Real.pi : ℂ)⁻¹ ^ n ∈ algClosureInC (modularField k (Fin.elim0 : Fin 0 → Mat2 ℂ)).toSubfield := by
      change IsAlgebraic _ _
      have : (Real.pi : ℂ)⁻¹ ^ n = algebraMap (modularField k _).toSubfield ℂ ⟨_, hK⟩ := rfl
      rw [this]
      exact isAlgebraic_algebraMap _
    have hR : (Real.pi : ℂ)⁻¹ ^ n ∈ modularRing k (Fin.elim0 : Fin 0 → Mat2 ℂ) :=
      (Set.ext_iff.mp htiers.2.2 _).mp ⟨hmem, halg⟩
    rw [hRing_eq] at hR
    exact hexcl.1 n hn hR
  have hnot_frac : ∀ (u : ℤ) (v : ℕ), 2 ≤ v → ¬ ((v : ℤ) ∣ u) →
      ∀ z : ℂ, z ^ v = (Real.pi : ℂ) ^ u → z ∉ env.FracP := by
    intro u v hv hndiv z hzv hmem
    have hxu_mem : (Real.pi : ℂ) ^ u ∈ (modularField k (Fin.elim0 : Fin 0 → Mat2 ℂ)).toSubfield :=
      (modularField k _).toSubfield.zpow_mem hpi_mem_K u
    have halg : z ∈ algClosureInC (modularField k (Fin.elim0 : Fin 0 → Mat2 ℂ)).toSubfield := by
      refine ⟨Polynomial.X ^ v - Polynomial.C ⟨(Real.pi : ℂ) ^ u, hxu_mem⟩, ?_, ?_⟩
      · intro h0
        have hdeg := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
        omega
      · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hzv]
        exact sub_self _
    have hK : z ∈ modularField k (Fin.elim0 : Fin 0 → Mat2 ℂ) :=
      (Set.ext_iff.mp htiers.1 z).mp ⟨hmem, halg⟩
    rw [hField_eq] at hK
    exact hexcl.2.2 u v hv hndiv z hzv hK
  refine ⟨?_, hnot_pow, ?_, hnot_frac, ?_, ?_⟩
  · simpa using hnot_pow 1 le_rfl
  · intro hmem
    have hK : (1 + (Real.pi : ℂ))⁻¹ ∈ modularField k (Fin.elim0 : Fin 0 → Mat2 ℂ) :=
      (modularField k _).inv_mem ((modularField k _).add_mem (modularField k _).one_mem hpi_mem_K)
    have halg : (1 + (Real.pi : ℂ))⁻¹ ∈ algClosureInC (modularField k (Fin.elim0 : Fin 0 → Mat2 ℂ)).toSubfield := by
      change IsAlgebraic _ _
      have : (1 + (Real.pi : ℂ))⁻¹ = algebraMap (modularField k _).toSubfield ℂ ⟨_, hK⟩ := rfl
      rw [this]
      exact isAlgebraic_algebraMap _
    have hE : (1 + (Real.pi : ℂ))⁻¹ ∈ modularExtRing k (Fin.elim0 : Fin 0 → Mat2 ℂ) :=
      (Set.ext_iff.mp htiers.2.1 _).mp ⟨hmem, halg⟩
    rw [hExt_eq] at hE
    exact hexcl.2.1 hE
  · refine hnot_frac 1 2 le_rfl (by omega) ((Real.sqrt Real.pi : ℝ) : ℂ) ?_
    rw [zpow_one, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  · intro n
    let c : k := ⟨((2 : ℂ) * Complex.I)⁻¹ ^ n, k.pow_mem h2I_inv_mem n⟩
    have hc0 : c ≠ 0 := by
      intro hc
      have hval : ((2 : ℂ) * Complex.I)⁻¹ ^ n = 0 := congrArg Subtype.val hc
      exact pow_ne_zero n (inv_ne_zero h2I_ne) hval
    have hpi_pow : (Real.pi : ℂ) ^ n = (c : ℂ) * tPi ^ (n : ℤ) := by
      rw [hpi_eq_tPi, mul_pow, zpow_natCast]
    have hocc : od.pw.occurring ((Real.pi : ℂ) ^ n) = {⟨(n : ℤ), fun _ => 0⟩} := by
      rw [hpi_pow, od.pw.occurring_smul hc0, od.pw.occurring_tPi_zpow]
    have hExt : (Real.pi : ℂ) ^ n ∈ modularExtRing k (Fin.elim0 : Fin 0 → Mat2 ℂ) := by
      rw [hExt_eq]
      exact (Algebra.adjoin k ({(Real.pi : ℂ), (Real.pi : ℂ)⁻¹} : Set ℂ)).pow_mem
        (Algebra.subset_adjoin (Or.inl rfl)) n
    have hne0 : (Real.pi : ℂ) ^ n ≠ 0 :=
      pow_ne_zero n (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hpw := c05_peter_weyl_exact_wan_degree_proved.2 k env 0 Fin.elim0 Fin.elim0 od.pw
    have hP : (Real.pi : ℂ) ^ n ∈ env.P := by
      rw [hpw.1 _ hExt, hocc]
      intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact Int.natCast_nonneg n
    have hdeg := (hpw.2.1 _ hExt hne0 hP).1
    have hsup : (od.pw.occurring ((Real.pi : ℂ) ^ n)).sup' (od.pw.occurring_nonempty hExt hne0)
        (DWeight Fin.elim0) = (n : ℤ) := by
      calc (od.pw.occurring ((Real.pi : ℂ) ^ n)).sup' (od.pw.occurring_nonempty hExt hne0)
            (DWeight Fin.elim0)
          = ({⟨(n : ℤ), fun _ => 0⟩} : Finset (PWWeight 0)).sup'
              (Finset.singleton_nonempty _) (DWeight Fin.elim0) := by congr 1
        _ = DWeight Fin.elim0 ⟨(n : ℤ), fun _ => 0⟩ := Finset.sup'_singleton _
        _ = (n : ℤ) := by simp [DWeight]
    rw [hsup] at hdeg
    omega

end NonPeriods

end
