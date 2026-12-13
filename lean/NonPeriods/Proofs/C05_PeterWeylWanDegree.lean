-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic

/-!
# C05: Peter–Weyl Extreme Weights, Exact Wan Degrees, and Minimum Monomial Cost

Derives the weight and cost formulas of Theorem 2 from the explicit bounds of
Lemmas 4.1 and 4.2 packaged in `ModularPeterWeylData`:
1. Unconditional extreme-weight characterization of `IrrepWeights d w` (minimum `w.b`,
   maximum `DWeight d w`, and equivalence with `[0, m - 1]`).
2. Effectiveness criterion `z ∈ P ↔ ∀ w ∈ occurring z, 0 ≤ w.b`, exact Wan degree formula
   `deg_Wan(z) = 1 + max_{w ∈ occ(z)} D(w)`, derivation of minimum polynomial representative
   cost from `polyCost_volume_bound` + `weight_lower_bound`, and exact Wan degree `d_i + 1`
   for every nonzero period matrix entry `A_i p q`.
-/

@[expose] public section

open scoped BigOperators

namespace NonPeriods

lemma wb_mem_irrepWeights {r : ℕ} (d : Fin r → ℕ) (w : PWWeight r) :
    w.b ∈ IrrepWeights d w :=
  ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩

lemma dWeight_mem_irrepWeights {r : ℕ} (d : Fin r → ℕ) (w : PWWeight r) :
    DWeight d w ∈ IrrepWeights d w :=
  ⟨w.a, fun _ => le_rfl, rfl⟩

lemma irrepWeights_bounds {r : ℕ} (d : Fin r → ℕ) (w : PWWeight r)
    {μ : ℤ} (hμ : μ ∈ IrrepWeights d w) : w.b ≤ μ ∧ μ ≤ DWeight d w := by
  rcases hμ with ⟨c, hc, rfl⟩
  constructor
  · have hnonneg : (0 : ℤ) ≤ ∑ i : Fin r, (c i : ℤ) * (d i : ℤ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    linarith
  · unfold DWeight
    have hle : ∑ i : Fin r, (c i : ℤ) * (d i : ℤ) ≤ ∑ i : Fin r, (w.a i : ℤ) * (d i : ℤ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hc i)) (Int.natCast_nonneg _)
    linarith

private lemma occurring_entry_eq {k : Subfield ℂ} {env : PeriodEnv k} {r : ℕ}
    {d : Fin r → ℕ} {A : Fin r → Mat2 ℂ} (pw : ModularPeterWeylData k env d A)
    (i : Fin r) (p q : Fin 2) :
    pw.occurring (A i p q) = {⟨0, Pi.single i 1⟩} := by
  fin_cases p <;> fin_cases q
  · have h := pw.occurring_linear_entry i 0 1 0 0 0 (Or.inl one_ne_zero)
    simpa using h
  · have h := pw.occurring_linear_entry i 0 0 0 1 0 (Or.inr (Or.inr (Or.inl one_ne_zero)))
    simpa using h
  · have h := pw.occurring_linear_entry i 0 0 1 0 0 (Or.inr (Or.inl one_ne_zero))
    simpa using h
  · have h := pw.occurring_linear_entry i 0 0 0 0 1 (Or.inr (Or.inr (Or.inr one_ne_zero)))
    simpa using h

theorem c05_peter_weyl_exact_wan_degree_proved :
    (∀ (r : ℕ) (d : Fin r → ℕ) (w : PWWeight r),
      w.b ∈ IrrepWeights d w ∧
      DWeight d w ∈ IrrepWeights d w ∧
      (∀ μ ∈ IrrepWeights d w, w.b ≤ μ ∧ μ ≤ DWeight d w) ∧
      (∀ m : ℕ, (∀ μ ∈ IrrepWeights d w, 0 ≤ μ ∧ μ ≤ (m : ℤ) - 1) ↔
        (0 ≤ w.b ∧ DWeight d w ≤ (m : ℤ) - 1))) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (r : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ)
      (pw : ModularPeterWeylData k env d A),
      (∀ z ∈ modularExtRing k A, z ∈ env.P ↔ ∀ w ∈ pw.occurring z, 0 ≤ w.b) ∧
      (∀ z (hz : z ∈ modularExtRing k A) (hz0 : z ≠ 0), z ∈ env.P →
        let hne := pw.occurring_nonempty hz hz0
        (env.degWan z : ℤ) = 1 + (pw.occurring z).sup' hne (DWeight d) ∧
        pw.polyCostPred z ((pw.occurring z).sup' hne (DWeight d)).toNat ∧
        (∀ C : ℕ, pw.polyCostPred z C →
          ((pw.occurring z).sup' hne (DWeight d)).toNat ≤ C)) ∧
      (∀ (i : Fin r) (p q : Fin 2), A i p q ≠ 0 →
        A i p q ∈ env.P ∧ env.degWan (A i p q) = d i + 1)) := by
  constructor
  · intro r d w
    refine ⟨wb_mem_irrepWeights d w, dWeight_mem_irrepWeights d w,
      fun _ hμ => irrepWeights_bounds d w hμ, ?_⟩
    intro m
    constructor
    · intro h
      exact ⟨(h w.b (wb_mem_irrepWeights d w)).1, (h (DWeight d w) (dWeight_mem_irrepWeights d w)).2⟩
    · rintro ⟨hb, hD⟩ μ hμ
      have hbd := irrepWeights_bounds d w hμ
      exact ⟨le_trans hb hbd.1, le_trans hbd.2 hD⟩
  · intro k env r d A pw
    have hiff : ∀ z ∈ modularExtRing k A, z ∈ env.P ↔ ∀ w ∈ pw.occurring z, 0 ≤ w.b := by
      intro z hz
      constructor
      · intro hzP w hw
        exact (pw.weight_lower_bound hz hzP le_rfl w hw w.b (wb_mem_irrepWeights d w)).1
      · intro hb
        exact (pw.effective_of_nonneg_b hz hb).1
    have hdeg : ∀ z (hz : z ∈ modularExtRing k A) (hz0 : z ≠ 0), z ∈ env.P →
        let hne := pw.occurring_nonempty hz hz0
        (env.degWan z : ℤ) = 1 + (pw.occurring z).sup' hne (DWeight d) ∧
        pw.polyCostPred z ((pw.occurring z).sup' hne (DWeight d)).toNat ∧
        (∀ C : ℕ, pw.polyCostPred z C →
          ((pw.occurring z).sup' hne (DWeight d)).toNat ≤ C) := by
      intro z hz hz0 hzP
      dsimp only
      set hne := pw.occurring_nonempty hz hz0
      have hb : ∀ w ∈ pw.occurring z, 0 ≤ w.b := (hiff z hz).mp hzP
      have hsup_le : (pw.occurring z).sup' hne (DWeight d) ≤ (env.degWan z : ℤ) - 1 := by
        refine Finset.sup'_le hne _ fun w hw => ?_
        exact (pw.weight_lower_bound hz hzP le_rfl w hw (DWeight d w)
          (dWeight_mem_irrepWeights d w)).2
      have hdeg_le : (env.degWan z : ℤ) ≤ 1 + (pw.occurring z).sup' hne (DWeight d) :=
        (pw.effective_of_nonneg_b hz hb).2.2 hne
      have hdeg_eq : (env.degWan z : ℤ) = 1 + (pw.occurring z).sup' hne (DWeight d) := by omega
      have hzRing : z ∈ modularRing k A := (pw.effective_of_nonneg_b hz hb).2.1
      refine ⟨hdeg_eq, pw.polyCost_attained hzRing hb hne, ?_⟩
      intro C hC
      have hvol : env.degWan z ≤ C + 1 := (pw.polyCost_volume_bound hzRing hC).2 hz0
      have hvolZ : (env.degWan z : ℤ) ≤ (C : ℤ) + 1 := by exact_mod_cast hvol
      have hMle : (pw.occurring z).sup' hne (DWeight d) ≤ (C : ℤ) := by omega
      omega
    refine ⟨hiff, hdeg, ?_⟩
    intro i p q hne0
    have hzExt : A i p q ∈ modularExtRing k A :=
      Algebra.subset_adjoin (Or.inr ⟨i, p, q, rfl⟩)
    have hocc : pw.occurring (A i p q) = {⟨0, Pi.single i 1⟩} :=
      occurring_entry_eq pw i p q
    have hzP : A i p q ∈ env.P := by
      rw [hiff _ hzExt, hocc]
      intro w hw
      rw [Finset.mem_singleton.mp hw]
    have hdeg_eq := (hdeg (A i p q) hzExt hne0 hzP).1
    have hsup_eq : (pw.occurring (A i p q)).sup' (pw.occurring_nonempty hzExt hne0) (DWeight d) =
        (d i : ℤ) := by
      have hsup_sing : ({⟨0, Pi.single i 1⟩} : Finset (PWWeight r)).sup'
          (Finset.singleton_nonempty _) (DWeight d) = DWeight d ⟨0, Pi.single i 1⟩ :=
        Finset.sup'_singleton _
      have hD : DWeight d ⟨0, Pi.single i 1⟩ = (d i : ℤ) := by
        unfold DWeight
        simp [Pi.single_apply]
      calc (pw.occurring (A i p q)).sup' (pw.occurring_nonempty hzExt hne0) (DWeight d)
          = ({⟨0, Pi.single i 1⟩} : Finset (PWWeight r)).sup'
              (Finset.singleton_nonempty _) (DWeight d) := by
            congr 1
        _ = (d i : ℤ) := hsup_sing.trans hD
    rw [hsup_eq] at hdeg_eq
    refine ⟨hzP, ?_⟩
    omega

end NonPeriods

end
