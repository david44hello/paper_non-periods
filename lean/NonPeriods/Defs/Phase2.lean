-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import NonPeriods.Deep.D01_DeltaPositivityAndMellin
public import NonPeriods.Deep.D03_LieSl2IdealSplitting
public import NonPeriods.Deep.D05_GeomIntegralityAndGaloisDescent
public import NonPeriods.Deep.PeterWeylEvaluation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Phase-2 Upgraded Interfaces (Stripping Eliminated Bucket-A Assumptions)

Defines the tightened Phase-2 interfaces where eliminated Bucket-A algebraic, analytic,
and representation-theoretic assumptions from Phase 1 are physically removed and derived
from the pure-Mathlib theorems in `NonPeriods/Deep/`:

1. `ModularPeterWeylDataP2`: defines `occurring` directly from the internal Peter–Weyl
   direct sum `DirectSum.IsInternal (CoordH.coefficientSpace k d)` and generic evaluation
   injectivity `Function.Injective (CoordH.periodEval k d A det_eq)`, removing ALL 8
   occurrence, polynomial-inclusion, and cost-attainment assumptions (`occurring_zero`,
   `occurring_nonempty`, `occurring_smul`, `occurring_tPi_zpow`, `occurring_linear_entry`,
   `occurring_sym2_col`, `effective_of_nonneg_b`, `polyCost_attained`) and replacing
   abstract `polyCostPred` with concrete `CoordH.PolyCost k d A`. The degree lower bound
   and polynomial-to-volume upper bound remain explicit geometric inputs.
2. `OrbitDescentDataP2`: drops `frac_descent`, `regular_descent`, and `entries_mem_P`;
   derives rational descent from a geometrically integral orbit lift via
   `D05.relAlgClosed_of_tensor_algClosure_isDomain`, derives regular descent from a
   faithfully flat orbit algebra lift via faithfully flat divisibility descent, and
   derives `entries_mem_P` from `ModularPeterWeylDataP2`.
3. `AdjointSeparationDataP2`: drops `kernelCoversFactor` and `not_covers_imp_adj_subset`;
   carries the concrete Lie homomorphisms `πH : 𝔤 →ₗ⁅ℂ⁆ (Fin r → sl2 ℂ)`, `π₀ : 𝔤 →ₗ⁅ℂ⁆ 𝔤₀`,
   and equivariant endomorphism embedding into `∀ α, Module.End ℂ (U α)` with individual
   weight intervals `[lo α, hi α]` of span `≤ d_min - 1`, deriving
   `sl2Factor i ≤ LieIdeal.map πH π₀.ker` unconditionally via
   `D03.prop_4_5_lie_weight_obstruction_of_end_embedding`.
4. `RamanujanDeltaDataP2`: drops `Lval_ne_zero` and `omega_plus_ne_zero`; ties `norm.Lval m`
   directly to Mathlib's actual `ModularForm.L deltaWeightPos CuspForm.discriminant (m : ℂ)`,
   deriving nonvanishing unconditionally from `D01.delta_L_ne_zero` and `A 0 0 0 ≠ 0`
   from `norm.omega_prod_ne_zero`.
-/

@[expose] public section

open scoped BigOperators

namespace NonPeriods

/-! ## 1. Peter–Weyl expansion and polynomial cost -/

/-- The algebraic Peter–Weyl decomposition and generic evaluation specify
the support. The degree bounds retain their geometric inputs. -/
structure ModularPeterWeylDataP2 (k : Subfield ℂ) (env : PeriodEnv k)
    {r : ℕ} (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ) where
  hd : ∀ i : Fin r, 1 ≤ d i
  det_eq : ∀ i : Fin r, Matrix.det (A i) = tPi ^ (d i)
  generic : Function.Injective (CoordH.periodEval k d A det_eq)
  internal : DirectSum.IsInternal (CoordH.coefficientSpace k d)
  occurring : ℂ → Finset (PWWeight r)
  occurring_eq : occurring = CoordH.evaluatedSupport det_eq internal
  weight_lower_bound :
    ∀ {z : ℂ} {m : ℕ}, z ∈ modularExtRing k A → z ∈ env.P → env.degWan z ≤ m →
      ∀ w ∈ occurring z, ∀ μ ∈ IrrepWeights d w, 0 ≤ μ ∧ μ ≤ (m : ℤ) - 1
  polyCost_volume_bound : ∀ {z : ℂ} {C : ℕ}, z ∈ modularRing k A → CoordH.PolyCost k d A z C →
    z ∈ env.P ∧ (z ≠ 0 → env.degWan z ≤ C + 1)

namespace ModularPeterWeylDataP2

variable {k : Subfield ℂ} {env : PeriodEnv k} {r : ℕ} {d : Fin r → ℕ} {A : Fin r → Mat2 ℂ}
  (pw : ModularPeterWeylDataP2 k env d A)

theorem pw_rule : CoordH.PeterWeylRule k d A pw.occurring := by
  rw [pw.occurring_eq]
  exact CoordH.support_rule pw.det_eq pw.generic pw.internal

theorem occurring_smul {c : k} {z : ℂ} (hc : c ≠ 0) :
    pw.occurring ((c : ℂ) * z) = pw.occurring z := by
  rw [pw.occurring_eq]
  exact CoordH.evaluatedSupport_smul pw.det_eq pw.generic pw.internal hc

theorem occurring_nonempty {z : ℂ} (hz : z ∈ modularExtRing k A) (hn : z ≠ 0) :
    (pw.occurring z).Nonempty :=
  pw.pw_rule.occurring_nonempty pw.det_eq hz hn

abbrev polyCostPred (_pw : ModularPeterWeylDataP2 k env d A) := CoordH.PolyCost k d A

end ModularPeterWeylDataP2

def ModularPeterWeylDataP2.toModularPeterWeylData {k : Subfield ℂ} {env : PeriodEnv k}
    {r : ℕ} {d : Fin r → ℕ} {A : Fin r → Mat2 ℂ}
    (pw : ModularPeterWeylDataP2 k env d A) : ModularPeterWeylData k env d A where
  hd := pw.hd
  det_eq := pw.det_eq
  occurring := pw.occurring
  occurring_zero := pw.pw_rule.occurring_zero pw.det_eq
  occurring_nonempty := pw.occurring_nonempty
  occurring_smul := pw.occurring_smul
  occurring_tPi_zpow := pw.pw_rule.occurring_tPi_zpow pw.det_eq
  occurring_linear_entry := pw.pw_rule.occurring_linear_entry pw.det_eq
  occurring_sym2_col := pw.pw_rule.occurring_sym2_col pw.det_eq
  weight_lower_bound := pw.weight_lower_bound
  effective_of_nonneg_b := by
    intro z hz hb
    have hring : z ∈ modularRing k A := pw.pw_rule.mem_modularRing_of_nonneg_b pw.det_eq hz hb
    by_cases hz0 : z = 0
    · subst hz0
      refine ⟨env.P.zero_mem, hring, fun hne => ?_⟩
      exfalso
      rw [pw.pw_rule.occurring_zero pw.det_eq] at hne
      exact Finset.not_nonempty_empty hne
    · have hne : (pw.occurring z).Nonempty := pw.occurring_nonempty hz hz0
      have hcost := pw.pw_rule.polyCost_attained pw.det_eq hring hb hne
      have hvol := pw.polyCost_volume_bound hring hcost
      refine ⟨hvol.1, hring, fun hne' => ?_⟩
      have hsup_nonneg : 0 ≤ (pw.occurring z).sup' hne' (DWeight d) := by
        rcases hne' with ⟨w, hw⟩
        have hbw : 0 ≤ w.b := hb w hw
        have hsum : 0 ≤ ∑ i : Fin r, (w.a i : ℤ) * (d i : ℤ) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hDw : 0 ≤ DWeight d w := by unfold DWeight; omega
        exact hDw.trans (Finset.le_sup' (DWeight d) hw)
      have hdeg := hvol.2 hz0
      have htoNat : (((pw.occurring z).sup' hne' (DWeight d)).toNat : ℤ) =
          (pw.occurring z).sup' hne' (DWeight d) := Int.toNat_of_nonneg hsup_nonneg
      have hdegZ : (env.degWan z : ℤ) ≤
          (((pw.occurring z).sup' hne' (DWeight d)).toNat : ℤ) + 1 := by
        exact_mod_cast hdeg
      linarith
  polyCostPred := pw.polyCostPred
  polyCost_volume_bound := pw.polyCost_volume_bound
  polyCost_attained := pw.pw_rule.polyCost_attained pw.det_eq

/-! ## 2. Tightened Orbit-Descent Interface (`OrbitDescentDataP2`) -/

/-- Every element of `modularField k A` is a ratio `a / b` (`a = b * z`, `b ≠ 0`)
of elements of `modularExtRing k A`. -/
theorem exists_modularExtRing_ratio {k : Subfield ℂ} {r : ℕ} {A : Fin r → Mat2 ℂ}
    {z : ℂ} (hz : z ∈ modularField k A) :
    ∃ a b : modularExtRing k A, (b : ℂ) ≠ 0 ∧ (a : ℂ) = (b : ℂ) * z := by
  let R := modularExtRing k A
  let F : IntermediateField k ℂ :=
    { carrier := { w : ℂ | ∃ a b : R, (b : ℂ) ≠ 0 ∧ (a : ℂ) = (b : ℂ) * w }
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast
        linear_combination (b₂ : ℂ) * h₁ + (b₁ : ℂ) * h₂
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast
        rw [h₁, h₂]
        ring
      inv_mem' := by
        rintro x ⟨a, b, hb, h⟩
        by_cases hx : x = 0
        · subst hx
          exact ⟨0, 1, one_ne_zero, by simp⟩
        · have ha : (a : ℂ) ≠ 0 := by rw [h]; exact mul_ne_zero hb hx
          refine ⟨b, a, ha, ?_⟩
          field_simp [hx]
          exact h.symm
      algebraMap_mem' := fun c => ⟨algebraMap k R c, 1, one_ne_zero, by simp⟩ }
  have hle : modularField k A ≤ F := by
    rw [modularField, IntermediateField.adjoin_le_iff]
    intro w hw
    have hwR : w ∈ R := by
      rcases hw with rfl | hm
      · exact Algebra.subset_adjoin (Set.mem_union_left _ (by simp))
      · exact Algebra.subset_adjoin (Set.mem_union_right _ hm)
    exact ⟨⟨w, hwR⟩, 1, one_ne_zero, by simp⟩
  exact hle hz

/-- Phase-2 tightened `OrbitDescentData`: removes `frac_descent`, `regular_descent`, and
`entries_mem_P` as raw conclusions, replacing them by the Lemma 3.3 geometrically integral
orbit-lift interface (`orbit_frac_lift`) and faithfully flat orbit-algebra lift interface
(`orbit_reg_lift`). -/
structure OrbitDescentDataP2 (k : Subfield ℂ) (env : PeriodEnv k)
    {r : ℕ} (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ) where
  pw : ModularPeterWeylDataP2 k env d A
  /-- Lemma 3.3 geometric-orbit lift: every fractional period `z ∈ Frac(P)` lifts to an
  element `F` of a geometrically integral field extension `L / K` (`K = modularField k A`)
  preserving polynomial relations over `K` (orbit propagation + evaluation at identity). -/
  orbit_frac_lift : ∀ {z : ℂ}, z ∈ env.FracP →
    ∃ (L : Type) (_ : Field L) (_ : Algebra (modularField k A) L)
      (_ : IsDomain (TensorProduct (modularField k A) L (AlgebraicClosure (modularField k A)))),
      ∃ F : L, ∀ p : Polynomial (modularField k A),
        Polynomial.aeval z p = 0 ↔ Polynomial.aeval F p = 0
  /-- Lemma 3.3 faithfully flat regular lift: every effective period `z ∈ P` lifts to an
  element `s` of a faithfully flat `modularExtRing k A`-algebra `S` preserving divisibility
  relations `a = b * z` from `modularExtRing k A`. -/
  orbit_reg_lift : ∀ {z : ℂ}, z ∈ env.P →
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra (modularExtRing k A) S)
      (_ : Module.FaithfullyFlat (modularExtRing k A) S),
      ∃ s : S, ∀ a b : modularExtRing k A,
        (a : ℂ) = (b : ℂ) * z →
        algebraMap (modularExtRing k A) S a = algebraMap (modularExtRing k A) S b * s

/-- Faithfully flat principal-ideal divisibility descent (`a ∈ (b)` upstairs ⇒ `a ∈ (b)`). -/
private theorem faithfullyFlat_dvd_descent {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (a b : R)
    (h : ∃ s : S, algebraMap R S a = algebraMap R S b * s) :
    ∃ r : R, a = b * r := by
  rcases h with ⟨s, hs⟩
  have hmem_map : algebraMap R S a ∈ (Ideal.span ({b} : Set R)).map (algebraMap R S) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact ⟨s, hs⟩
  have hmem_comap : a ∈ ((Ideal.span ({b} : Set R)).map (algebraMap R S)).comap (algebraMap R S) :=
    Ideal.mem_comap.mpr hmem_map
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at hmem_comap
  exact Ideal.mem_span_singleton.mp hmem_comap

/-- Derive `OrbitDescentData` (proving `frac_descent`, `regular_descent`, and `entries_mem_P`
unconditionally via `D05.relAlgClosed_of_tensor_algClosure_isDomain`, faithfully flat descent,
and `ModularPeterWeylDataP2`)! -/
def OrbitDescentDataP2.toOrbitDescentData {k : Subfield ℂ} {env : PeriodEnv k}
    {r : ℕ} {d : Fin r → ℕ} {A : Fin r → Mat2 ℂ}
    (h : OrbitDescentDataP2 k env d A) : OrbitDescentData k env d A :=
  let pw1 := h.pw.toModularPeterWeylData
  have hfrac : ∀ {z : ℂ}, z ∈ env.FracP → z ∈ algClosureInC (modularField k A).toSubfield →
      z ∈ modularField k A := by
    intro z hzP hzAlg
    rcases h.orbit_frac_lift hzP with ⟨L, hFL, hAlgL, hDom, F, hiff⟩
    let _ : Field L := hFL
    let _ : Algebra (modularField k A) L := hAlgL
    let _ : IsDomain (TensorProduct (modularField k A) L (AlgebraicClosure (modularField k A))) := hDom
    rcases hzAlg with ⟨p, hp0, hpeval⟩
    have hpF : Polynomial.aeval F p = 0 := (hiff p).mp hpeval
    have hFalg : IsAlgebraic (modularField k A) F := ⟨p, hp0, hpF⟩
    rcases relAlgClosed_of_tensor_algClosure_isDomain (modularField k A) L F hFalg with ⟨c, hc⟩
    have hlinF : Polynomial.aeval F (Polynomial.X - Polynomial.C c) = 0 := by
      simp [hc]
    have hlinz : Polynomial.aeval z (Polynomial.X - Polynomial.C c) = 0 := (hiff _).mpr hlinF
    have hzc : z = (c : ℂ) := by
      have h0 : z - (c : ℂ) = 0 := by simpa using hlinz
      exact sub_eq_zero.mp h0
    rw [hzc]
    exact c.2
  have hreg : ∀ {z : ℂ}, z ∈ env.P → z ∈ algClosureInC (modularField k A).toSubfield →
      z ∈ modularExtRing k A := by
    intro z hzP hzAlg
    have hzFrac : z ∈ env.FracP := by
      change z ∈ (env.FracP : Set ℂ)
      rw [env.FracP_eq]
      exact IntermediateField.subset_adjoin k (env.P : Set ℂ) hzP
    have hzK : z ∈ modularField k A := hfrac hzFrac hzAlg
    rcases exists_modularExtRing_ratio hzK with ⟨a, b, hbne, hab⟩
    rcases h.orbit_reg_lift hzP with ⟨S, hCRS, hAlgS, hFF, s, hs⟩
    let _ : CommRing S := hCRS
    let _ : Algebra (modularExtRing k A) S := hAlgS
    let _ : Module.FaithfullyFlat (modularExtRing k A) S := hFF
    have hdvd : ∃ r : modularExtRing k A, a = b * r :=
      faithfullyFlat_dvd_descent a b ⟨s, hs a b hab⟩
    rcases hdvd with ⟨u, hu⟩
    have hval : (a : ℂ) = (b : ℂ) * (u : ℂ) := by exact_mod_cast hu
    have hzu : z = (u : ℂ) := mul_left_cancel₀ hbne (hab.symm.trans hval)
    rw [hzu]
    exact u.2
  have hentries : ∀ (i : Fin r) (p q : Fin 2), A i p q ∈ env.P := by
    intro i p q
    by_cases h0 : A i p q = 0
    · rw [h0]; exact env.P.zero_mem
    · have hmem : A i p q ∈ modularExtRing k A :=
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, p, q, rfl⟩)
      have hocc : pw1.occurring (A i p q) = {⟨0, Pi.single i 1⟩} := by
        fin_cases p <;> fin_cases q
        · simpa using pw1.occurring_linear_entry i 0 1 0 0 0 (Or.inl one_ne_zero)
        · simpa using pw1.occurring_linear_entry i 0 0 0 1 0 (Or.inr (Or.inr (Or.inl one_ne_zero)))
        · simpa using pw1.occurring_linear_entry i 0 0 1 0 0 (Or.inr (Or.inl one_ne_zero))
        · simpa using pw1.occurring_linear_entry i 0 0 0 0 1 (Or.inr (Or.inr (Or.inr one_ne_zero)))
      exact (pw1.effective_of_nonneg_b hmem (fun w hw => by
        rw [hocc, Finset.mem_singleton] at hw
        subst hw; exact le_rfl)).1
  { pw := pw1
    frac_descent := hfrac
    regular_descent := hreg
    entries_mem_P := hentries }

/-! ## 3. Tightened Proposition 4.5 Interface (`AdjointSeparationDataP2`) -/

/-- Phase-2 tightened `AdjointSeparationData`: removes `kernelCoversFactor` and
`not_covers_imp_adj_subset` completely, replacing them with the concrete Lie homomorphisms
`πH : 𝔤 →ₗ⁅ℂ⁆ (Fin r → sl2 ℂ)`, `π₀ : 𝔤 →ₗ⁅ℂ⁆ 𝔤₀`, and injective `δ`-equivariant
endomorphism embedding into `∀ α, Module.End ℂ (U α)` with individual weight intervals
`[lo α, hi α]` of length `≤ d_min - 1`. Factor coverage `sl2Factor i ≤ LieIdeal.map πH π₀.ker`
is proved unconditionally via `D03.prop_4_5_lie_weight_obstruction_of_end_embedding`. -/
structure AdjointSeparationDataP2 (k : Subfield ℂ) (L : IntermediateField k ℂ)
    {r : ℕ} (d_min : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ) where
  hd_min : 1 ≤ d_min
  hd_ge : ∀ i : Fin r, d_min ≤ d i
  tPi_mem_L : tPi ∈ L
  det_eq : ∀ i : Fin r, Matrix.det (A i) = tPi ^ (d i)
  𝔤 : Type
  𝔤₀ : Type
  [instLieRingG : LieRing 𝔤]
  [instLieAlgG : LieAlgebra ℂ 𝔤]
  [instLieRingG0 : LieRing 𝔤₀]
  [instLieAlgG0 : LieAlgebra ℂ 𝔤₀]
  πH : 𝔤 →ₗ⁅ℂ⁆ (Fin r → sl2 ℂ)
  π₀ : 𝔤 →ₗ⁅ℂ⁆ 𝔤₀
  hπH_surj : Function.Surjective πH
  hπ₀_surj : Function.Surjective π₀
  δ_𝔤 : Module.End ℂ 𝔤
  δ₀ : Module.End ℂ 𝔤₀
  hδ₀ : ∀ x : 𝔤, π₀ (δ_𝔤 x) = δ₀ (π₀ x)
  hδH : ∀ (i : Fin r) (x : 𝔤), (πH (δ_𝔤 x)) i = adDiagSl2 (d i) ((πH x) i)
  Index : Type
  U : Index → Type
  [instAddU : ∀ α, AddCommGroup (U α)]
  [instModU : ∀ α, Module ℂ (U α)]
  ιU : Index → Type
  [instFinU : ∀ α, Fintype (ιU α)]
  [instDecU : ∀ α, DecidableEq (ιU α)]
  bU : ∀ α, Module.Basis (ιU α) ℂ (U α)
  H_U : ∀ α, Module.End ℂ (U α)
  wt : ∀ α, ιU α → ℤ
  lo : Index → ℤ
  hi : Index → ℤ
  heig : ∀ α (j : ιU α), H_U α (bU α j) = (wt α j : ℂ) • bU α j
  hlo : ∀ α (j : ιU α), lo α ≤ wt α j
  hhi : ∀ α (j : ιU α), wt α j ≤ hi α
  h_len : ∀ α, hi α - lo α ≤ (d_min : ℤ) - 1
  emb : 𝔤₀ →ₗ[ℂ] ∀ α : Index, Module.End ℂ (U α)
  hemb_inj : Function.Injective emb
  hemb_eq : ∀ (u : 𝔤₀) (α : Index), emb (δ₀ u) α = adEnd (H_U α) (emb u α)
  /-- Orbit-to-`trdeg` lower bound once `ker π₀` covers every `sl2Factor i`. -/
  orbit_trdeg_ge :
    (∀ i : Fin r, sl2Factor i ≤ LieIdeal.map πH π₀.ker) →
    (3 * r : Cardinal) ≤ Algebra.trdeg L (IntermediateField.adjoin L (matEntries A))

attribute [instance] AdjointSeparationDataP2.instLieRingG AdjointSeparationDataP2.instLieAlgG
  AdjointSeparationDataP2.instLieRingG0 AdjointSeparationDataP2.instLieAlgG0
  AdjointSeparationDataP2.instAddU AdjointSeparationDataP2.instModU
  AdjointSeparationDataP2.instFinU AdjointSeparationDataP2.instDecU

/-- Unconditional Lie-algebraic kernel coverage from `AdjointSeparationDataP2` via
`D03.prop_4_5_lie_weight_obstruction_of_end_embedding`. -/
theorem AdjointSeparationDataP2.kernel_covers_all {k : Subfield ℂ} {L : IntermediateField k ℂ}
    {r d_min : ℕ} {d : Fin r → ℕ} {A : Fin r → Mat2 ℂ}
    (h : AdjointSeparationDataP2 k L d_min d A) :
    ∀ i : Fin r,
      sl2Factor i ≤ LieIdeal.map h.πH h.π₀.ker ∧
      Function.Surjective (fun x : h.π₀.ker => (h.πH x.1) i) :=
  prop_4_5_lie_weight_obstruction_of_end_embedding d_min d h.hd_min h.hd_ge
    h.πH h.π₀ h.hπH_surj h.hπ₀_surj h.δ_𝔤 h.δ₀ h.hδ₀ h.hδH
    h.U h.ιU h.bU h.H_U h.wt h.lo h.hi h.heig h.hlo h.hhi h.h_len
    h.emb h.hemb_inj h.hemb_eq

/-- Derive Phase-1 `AdjointSeparationData` from `AdjointSeparationDataP2` (for interoperability). -/
def AdjointSeparationDataP2.toAdjointSeparationData {k : Subfield ℂ} {L : IntermediateField k ℂ}
    {r d_min : ℕ} {d : Fin r → ℕ} {A : Fin r → Mat2 ℂ}
    (h : AdjointSeparationDataP2 k L d_min d A) : AdjointSeparationData k L d_min d A where
  hd_min := h.hd_min
  hd_ge := h.hd_ge
  tPi_mem_L := h.tPi_mem_L
  det_eq := h.det_eq
  lo := 0
  hi := (d_min : ℤ) - 1
  h_len := by omega
  kernelCoversFactor := fun i => sl2Factor i ≤ LieIdeal.map h.πH h.π₀.ker
  not_covers_imp_adj_subset := fun i hnc => absurd (h.kernel_covers_all i).1 hnc
  orbit_trdeg_ge := h.orbit_trdeg_ge

/-- Phase-2 tightened `TowerNewformSupply` using `AdjointSeparationDataP2`. -/
structure TowerNewformSupplyP2 (k : Subfield ℂ) (env : PeriodEnv k) (m : ℕ) where
  hm : 2 ≤ m
  family : ∀ r : ℕ, Σ' (A : Fin r → Mat2 ℂ),
    (∀ i p q, A i p q ∈ env.towerField m) ∧
    (tPi ∈ env.towerField m) ∧
    Nonempty (AdjointSeparationDataP2 k
      (IntermediateField.adjoin (env.towerField (m - 1)) {tPi} |>.restrictScalars k)
      (m - 1) (fun _ => m - 1) A)

/-- Derive Phase-1 `TowerNewformSupply` from `TowerNewformSupplyP2`. -/
def TowerNewformSupplyP2.toTowerNewformSupply {k : Subfield ℂ} {env : PeriodEnv k} {m : ℕ}
    (h : TowerNewformSupplyP2 k env m) : TowerNewformSupply k env m where
  hm := h.hm
  family r :=
    let ⟨A, hA, ht, hne⟩ := h.family r
    ⟨A, hA, ht, Nonempty.map AdjointSeparationDataP2.toAdjointSeparationData hne⟩

/-! ## 4. Tightened Ramanujan `Δ` Interface (`RamanujanDeltaDataP2`) -/

/-- Phase-2 tightened `RamanujanDeltaData`: removes BOTH `Lval_ne_zero` and
`omega_plus_ne_zero`! Ties `norm.Lval m` directly to Mathlib's actual
`ModularForm.L deltaWeightPos CuspForm.discriminant (m : ℂ)`, deriving nonvanishing
unconditionally from `D01.delta_L_ne_zero` and `A 0 0 0 ≠ 0` from `norm.omega_prod_ne_zero`. -/
structure RamanujanDeltaDataP2 (k : Subfield ℂ) (env : PeriodEnv k) (A : Fin 1 → Mat2 ℂ) where
  orbit : OrbitDescentDataP2 k env (fun _ => 11) A
  norm : RealCoeffPeterssonData k 11 (A 0)
  gpc : ModularGPCData k 1 (fun _ => 11) A
  /-- `norm.Lval m` IS Mathlib's actual `L`-value of `CuspForm.discriminant` for all `m ≥ 1`. -/
  Lval_eq : ∀ m : ℕ, 1 ≤ m →
    norm.Lval m = ModularForm.L deltaWeightPos CuspForm.discriminant (m : ℂ)
  L1_rel : ∃ c₁ : k, c₁ ≠ 0 ∧ norm.Lval 1 = (c₁ : ℂ) * tPi ^ (-10 : ℤ) * A 0 0 0
  L2_rel : ∃ c₂ : k, c₂ ≠ 0 ∧ norm.Lval 2 = (c₂ : ℂ) * tPi ^ (-9 : ℤ) * A 0 1 0
  rogers_effective : ∀ m : ℕ, 12 ≤ m → norm.Lval m ∈ env.P
  I_mem_k : Complex.I ∈ k

/-- Derive Phase-1 `RamanujanDeltaData` unconditionally from `RamanujanDeltaDataP2`
(proving `Lval_ne_zero` from `D01.delta_L_ne_zero` and `omega_plus_ne_zero` from
`norm.omega_prod_ne_zero`). -/
def RamanujanDeltaDataP2.toRamanujanDeltaData {k : Subfield ℂ} {env : PeriodEnv k}
    {A : Fin 1 → Mat2 ℂ} (Δ : RamanujanDeltaDataP2 k env A) :
    RamanujanDeltaData k env A where
  orbit := Δ.orbit.toOrbitDescentData
  norm := Δ.norm
  gpc := Δ.gpc
  Lval_ne_zero := fun m hm => by
    rw [Δ.Lval_eq m hm]
    exact delta_L_ne_zero m hm
  L1_rel := Δ.L1_rel
  L2_rel := Δ.L2_rel
  rogers_effective := Δ.rogers_effective
  omega_plus_ne_zero := left_ne_zero_of_mul Δ.norm.omega_prod_ne_zero
  I_mem_k := Δ.I_mem_k

end NonPeriods

end
