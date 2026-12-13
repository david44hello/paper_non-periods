-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import NonPeriods.Proofs.C09_FullMonodromyAndGPC

@[expose] public section

open scoped BigOperators

namespace NonPeriods

namespace CriticalPeriods

variable {k : Subfield ℂ} {env : PeriodEnv k} {r : ℕ} {d : Fin r → ℕ} {A : Fin r → Mat2 ℂ}

theorem t_ne : tPi ≠ 0 := by
  unfold tPi
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem entry_mem (k : Subfield ℂ) (A : Fin r → Mat2 ℂ) (i : Fin r) (p q : Fin 2) :
    A i p q ∈ modularExtRing k A :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, p, q, rfl⟩)

theorem inv_pow_mem (k : Subfield ℂ) (A : Fin r → Mat2 ℂ) (n : ℕ) :
    tPi ^ (-(n : ℤ)) ∈ modularExtRing k A := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact (modularExtRing k A).pow_mem (Algebra.subset_adjoin (by simp)) n

/-- A negative lowest weight excludes membership in the effective ring. -/
theorem negative_weight (pw : ModularPeterWeylData k env d A) {z : ℂ} {w : PWWeight r}
    (hz : z ∈ modularExtRing k A) (ho : pw.occurring z = {w}) (hb : w.b < 0) :
    z ∉ env.P := by
  intro hp
  have hmin : w.b ∈ IrrepWeights d w := ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  exact hb.not_ge (pw.weight_lower_bound hz hp le_rfl w (by rw [ho]; simp) _ hmin).1

/-- For a single weight of Tate exponent zero, the two bounds meet at the top weight plus one. -/
theorem degree (pw : ModularPeterWeylData k env d A) {z : ℂ} (i : Fin r) (a : ℕ)
    (hz : z ∈ modularExtRing k A)
    (ho : pw.occurring z = {⟨0, Pi.single i a⟩}) :
    z ∈ env.P ∧ env.degWan z = a * d i + 1 := by
  let w : PWWeight r := ⟨0, Pi.single i a⟩
  have hw : w ∈ pw.occurring z := by rw [ho]; exact Finset.mem_singleton_self _
  have heff := pw.effective_of_nonneg_b hz (by
    rw [ho]
    intro v hv
    rw [Finset.mem_singleton.mp hv])
  have hmax : DWeight d w ∈ IrrepWeights d w := ⟨w.a, fun _ => le_rfl, rfl⟩
  have hlo := (pw.weight_lower_bound hz heff.1 le_rfl w hw _ hmax).2
  have hhi := heff.2.2 ⟨w, hw⟩
  simp only [ho, Finset.sup'_singleton] at hhi
  have hdeg : DWeight d w = (a : ℤ) * d i := by
    simp [DWeight, w, Pi.single_apply]
  change (env.degWan z : ℤ) ≤ 1 + DWeight d w at hhi
  rw [hdeg] at hlo hhi
  refine ⟨heff.1, ?_⟩
  have heq : (env.degWan z : ℤ) = (a : ℤ) * d i + 1 := by omega
  exact_mod_cast heq

/-- Theorem 7.2 for the normalization and weight inputs. The raw value is recovered by
multiplying the normalized value by the inverse Tate power. -/
theorem critical (orbit : OrbitDescentData k env d A) (i : Fin r)
    (norm : ModularNormalizationData k (d i) (A i))
    (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ d i) (hne : norm.Lval j ≠ 0) :
    (tPi ^ (d i - j) * norm.Lval j ∈ env.P ∧
      env.degWan (tPi ^ (d i - j) * norm.Lval j) = d i + 1) ∧
    (j ≤ d i - 1 → norm.Lval j ∉ env.P) := by
  obtain ⟨α, β, hlin, hcoeff⟩ := norm.crit_lincomb j hj hj'
  let z := tPi ^ (d i - j) * norm.Lval j
  let S := modularExtRing k A
  have hz : z ∈ S := by
    unfold z
    rw [hlin]
    exact S.add_mem (S.mul_mem (S.algebraMap_mem α) (entry_mem k A i 0 0))
      (S.mul_mem (S.algebraMap_mem β) (entry_mem k A i 1 0))
  have hocc (b : ℤ) : orbit.pw.occurring (tPi ^ b * z) = {⟨b, Pi.single i 1⟩} := by
    have hc := orbit.pw.occurring_linear_entry i b α β 0 0
      ((hcoeff hne).imp_right Or.inl)
    simpa [z, hlin] using hc
  constructor
  · have hzero := hocc 0
    rw [zpow_zero, one_mul] at hzero
    simpa only [one_mul] using degree orbit.pw i 1 hz hzero
  · intro hjm
    have hraw : tPi ^ (-((d i - j : ℕ) : ℤ)) * z = norm.Lval j := by
      unfold z
      rw [zpow_neg, zpow_natCast, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ t_ne), one_mul]
    rw [← hraw]
    exact negative_weight orbit.pw (S.mul_mem (inv_pow_mem k A _) hz) (hocc _)
      (by simp; omega)


/-- Over a field containing the imaginary unit, the Tate period and π generate one another. -/
theorem t_iff_pi (F : IntermediateField k ℂ) (hi : Complex.I ∈ k) :
    tPi ∈ F ↔ (Real.pi : ℂ) ∈ F := by
  have hI : Complex.I ∈ F := F.algebraMap_mem ⟨_, hi⟩
  have htwo : (2 : ℂ) ∈ F := by simp
  constructor
  · intro ht
    have h : (Real.pi : ℂ) = tPi / (2 * Complex.I) := by
      rw [eq_div_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero), tPi]
      ring
    rw [h]
    exact F.div_mem ht (F.mul_mem htwo hI)
  · exact fun hp => F.mul_mem (F.mul_mem htwo hp) hI

theorem scaled_iff (F : IntermediateField k ℂ) {u z : ℂ} (hu : u ∈ F) (hne : u ≠ 0)
    {c : k} (hc : c ≠ 0) (e : ℤ) :
    (c : ℂ) * u ^ e * z ∈ F ↔ z ∈ F := by
  have h₁ : (c : ℂ) * u ^ e ∈ F := F.mul_mem (F.algebraMap_mem c) (F.pow_mem hu e)
  have h₂ : (c : ℂ) * u ^ e ≠ 0 :=
    mul_ne_zero (fun h => hc (Subtype.ext h)) (zpow_ne_zero _ hne)
  refine ⟨fun h => ?_, F.mul_mem h₁⟩
  simpa only [← mul_assoc, inv_mul_cancel₀ h₂, one_mul] using F.mul_mem (F.inv_mem h₁) h

variable {B : Fin 1 → Mat2 ℂ} (Δ : RamanujanDeltaData k env B)

/-- The parity-normalized L-values recover the entire first column. -/
theorem first_column (F : IntermediateField k ℂ) (ht : tPi ∈ F) :
    (Δ.norm.Lval 1 ∈ F ↔ B 0 0 0 ∈ F) ∧ (Δ.norm.Lval 2 ∈ F ↔ B 0 1 0 ∈ F) := by
  obtain ⟨_, hc₁, h₁⟩ := Δ.L1_rel
  obtain ⟨_, hc₂, h₂⟩ := Δ.L2_rel
  rw [h₁, h₂]
  exact ⟨scaled_iff F ht t_ne hc₁ _, scaled_iff F ht t_ne hc₂ _⟩

theorem delta_field :
    IntermediateField.adjoin k {(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2, B 0 0 1} =
      modularField k B := by
  let F := IntermediateField.adjoin k {(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2, B 0 0 1}
  let M := modularField k B
  apply le_antisymm
  · have ht : tPi ∈ M := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hm (p q : Fin 2) : B 0 p q ∈ M :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨0, p, q, rfl⟩)
    have hcol := first_column Δ M ht
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (rfl | rfl | rfl | rfl)
    · exact (t_iff_pi M Δ.I_mem_k).mp ht
    · exact hcol.1.mpr (hm 0 0)
    · exact hcol.2.mpr (hm 1 0)
    · exact hm 0 1
  · have ht : tPi ∈ F := (t_iff_pi F Δ.I_mem_k).mpr
      (IntermediateField.subset_adjoin _ _ (by simp))
    have hcol := first_column Δ F ht
    have ha := hcol.1.mp (IntermediateField.subset_adjoin _ _ (by simp))
    have hc := hcol.2.mp (IntermediateField.subset_adjoin _ _ (by simp))
    have hb : B 0 0 1 ∈ F := IntermediateField.subset_adjoin _ _ (by simp)
    have hd : (B 0).det ∈ F := by
      rw [Δ.norm.det_eq]
      exact F.toSubalgebra.pow_mem ht 11
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (rfl | ⟨i, p, q, rfl⟩)
    · exact ht
    · rw [Subsingleton.elim i 0]
      exact ModularGenerators.matrix_entries F _ hd hb hc
        (by rw [ite_eq_right Δ.omega_plus_ne_zero]; exact ha) p q

theorem delta_petersson :
    Δ.norm.petersson ∈ IntermediateField.adjoin k {(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2} := by
  let F := IntermediateField.adjoin k {(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2}
  have ht := (t_iff_pi F Δ.I_mem_k).mpr (IntermediateField.subset_adjoin _ _ (by simp))
  have hcol := first_column Δ F ht
  obtain ⟨_, hc, hpet⟩ := Δ.norm.petersson_rel
  rw [hpet]
  apply (scaled_iff F ht t_ne hc _).mpr
  exact F.mul_mem (hcol.1.mp (IntermediateField.subset_adjoin _ _ (by simp)))
    (hcol.2.mp (IntermediateField.subset_adjoin _ _ (by simp)))


theorem delta_classification :
    (∀ m : ℕ, 1 ≤ m → (Δ.norm.Lval m ∈ env.P ↔ 11 ≤ m)) ∧
      env.degWan (Δ.norm.Lval 11) = 12 := by
  have hcrit (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ 11) :=
    critical Δ.orbit 0 Δ.norm.toModularNormalizationData m hm hu (Δ.Lval_ne_zero m hm)
  have htop : Δ.norm.Lval 11 ∈ env.P ∧ env.degWan (Δ.norm.Lval 11) = 12 := by
    simpa using (hcrit 11 (by decide) le_rfl).1
  refine ⟨fun m hm => ⟨fun hp => ?_, fun h => ?_⟩, htop.2⟩
  · by_contra h
    exact (hcrit m hm (by omega)).2 (by norm_num; omega) hp
  · rcases h.eq_or_lt with rfl | hlt
    · exact htop.1
    · exact Δ.rogers_effective m hlt

theorem range_three (a b c : ℂ) : Set.range ![a,b,c] = {a,b,c} := by
  ext x
  simp [eq_comm]
  tauto

theorem range_four (a b c e : ℂ) : Set.range ![a,b,c,e] = {a,b,c,e} := by
  ext x
  simp [eq_comm]
  tauto

theorem trdeg_three {a b c e : ℂ} (hx : AlgebraicIndependent k ![a,b,c,e]) {p : ℂ}
    (hp : p ∈ IntermediateField.adjoin k {a,b,c}) :
    Algebra.trdeg k (IntermediateField.adjoin k (insert p {a,b,c})) = 3 := by
  have hfield : IntermediateField.adjoin k (insert p {a,b,c}) =
      IntermediateField.adjoin k {a,b,c} :=
    le_antisymm (IntermediateField.adjoin_le_iff.mpr
      (Set.insert_subset hp (IntermediateField.subset_adjoin _ _)))
      (IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _))
  have hy : AlgebraicIndependent k ![a,b,c] := by
    have he : ![a,b,c,e] ∘ (Fin.castSucc : Fin 3 → Fin 4) = ![a,b,c] := by
      funext i
      fin_cases i <;> rfl
    rw [← he]
    exact hx.comp _ (Fin.castSucc_injective _)
  rw [hfield]
  have hh := (ModularGenerators.independent_iff _).mp hy
  rw [range_three] at hh
  simpa [Cardinal.mk_fintype] using hh

/-- Corollary 5.5(1) for the field of the four entries themselves. Adjoining the
Tate period is algebraic since its eleventh power is the determinant. -/
theorem delta_matrix_trdeg {B : Fin 1 → Mat2 ℂ}
    (gpc : ModularGPCData k 1 (fun _ => 11) B) :
    Algebra.trdeg k (IntermediateField.adjoin k (matEntries B)) = 4 := by
  let F := IntermediateField.adjoin k (matEntries B)
  have hm (p q : Fin 2) : B 0 p q ∈ F :=
    IntermediateField.subset_adjoin _ _ ⟨0, p, q, rfl⟩
  have hd : tPi ^ (11 : ℕ) ∈ F := by
    rw [← show (B 0).det = tPi ^ (11 : ℕ) from gpc.det_eq 0, Matrix.det_fin_two]
    exact F.sub_mem (F.mul_mem (hm 0 0) (hm 1 1)) (F.mul_mem (hm 0 1) (hm 1 0))
  have ht : IsAlgebraic F tPi := IsAlgebraic.of_pow (n := 11) (by decide)
    (isAlgebraic_algebraMap (⟨_, hd⟩ : F))
  have : Algebra.IsAlgebraic F (IntermediateField.adjoin F {tPi}) :=
    IntermediateField.isAlgebraic_adjoin_simple ht.isIntegral
  have he : (IntermediateField.adjoin F {tPi}).restrictScalars k = modularField k B := by
    rw [IntermediateField.adjoin_adjoin_left, Set.union_comm, Set.singleton_union]
    rfl
  have htr := (c09_full_monodromy_and_modular_gpc_proved.2.2 k 1 _ B gpc).2.2
  rw [← he] at htr
  change Algebra.trdeg k (IntermediateField.adjoin F {tPi}) = _ at htr
  rw [← trdeg_add_eq k F, trdeg_eq_zero (R := F), add_zero] at htr
  norm_num at htr
  exact htr

end CriticalPeriods

open CriticalPeriods

/-- Positive finite Euler products on the imaginary axis, the critical-value weight
calculation and the consequences of the specified Delta data. The nonvanishing used
for the classification is an input, independent of the finite product calculation. -/
theorem c10_ramanujan_delta_and_raw_critical_l_values_proved :
    (∀ (y : ℝ) (N : ℕ), 0 < y →
      0 < Real.exp (-2 * Real.pi * y) *
        ∏ n ∈ Finset.Icc 1 N, (1 - Real.exp (-2 * Real.pi * (n : ℝ) * y)) ^ 24) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (r : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ)
      (_orbit : OrbitDescentData k env d A) (i : Fin r)
      (norm : ModularNormalizationData k (d i) (A i)),
      2 ≤ d i → ∀ j : ℕ, 1 ≤ j → j ≤ d i → norm.Lval j ≠ 0 →
      (tPi ^ (d i - j) * norm.Lval j ∈ env.P ∧
        env.degWan (tPi ^ (d i - j) * norm.Lval j) = d i + 1) ∧
      (j ≤ d i - 1 → norm.Lval j ∉ env.P)) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (A : Fin 1 → Mat2 ℂ)
      (Δ : RamanujanDeltaData k env A),
      let S4 : Set ℂ := {(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2, A 0 0 1}
      let S3 : Set ℂ := {(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2}
      IntermediateField.adjoin k S4 = modularField k A ∧
      Algebra.trdeg k (IntermediateField.adjoin k S4) = 4 ∧
      AlgebraicIndependent k ![(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2, A 0 0 1] ∧
      Δ.norm.petersson ∈ IntermediateField.adjoin k S3 ∧
      Algebra.trdeg k (IntermediateField.adjoin k (insert Δ.norm.petersson S3)) = 3 ∧
      (∀ m : ℕ, 1 ≤ m → (Δ.norm.Lval m ∈ env.P ↔ 11 ≤ m)) ∧
      env.degWan (Δ.norm.Lval 11) = 12) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y N hy
    refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun n hn => pow_pos
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr ?_)) _)
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) hn') hy
  · intro k env r d A orbit i norm _ j hj hu hne
    exact critical orbit i norm j hj hu hne
  · intro k env A Δ
    dsimp only
    have he := delta_field Δ
    have ht : Algebra.trdeg k (IntermediateField.adjoin k
        {(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2, A 0 0 1}) = 4 := by
      rw [he, (c09_full_monodromy_and_modular_gpc_proved.2.2 k 1 _ A Δ.gpc).2.2]
      norm_num
    have hi : AlgebraicIndependent k
        ![(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2, A 0 0 1] := by
      apply (ModularGenerators.independent_iff _).mpr
      rw [range_four]
      simpa [Cardinal.mk_fintype] using ht
    have hp := delta_petersson Δ
    exact ⟨he, ht, hi, hp, trdeg_three hi hp, delta_classification Δ⟩

end NonPeriods

end
