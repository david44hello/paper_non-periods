-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import NonPeriods.Defs.Phase2
public import NonPeriods.Deep.D01_DeltaPositivityAndMellin
public import NonPeriods.Deep.D02_CMNonvanishingAndViuSosCube
public import NonPeriods.Deep.D03_LieSl2IdealSplitting
public import NonPeriods.Deep.D04_TranscendentalPi
public import NonPeriods.Deep.D05_GeomIntegralityAndGaloisDescent
public import NonPeriods.Deep.D06_PeterWeylCoordRingAndRep
public import NonPeriods.Deep.D07_MonodromyStepsAndHodgeDescent
public import NonPeriods.Deep.D08_TateWeightDirect
public import NonPeriods.Deep.D09_CechAndToricBoundaryCores
public import NonPeriods.Deep.D10_TonelliSubgraphAndCMTorusRank
public import NonPeriods.Deep.D11_RightTranslationAndGoursat
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import NonPeriods.Proofs.C01_SncSuspensionAndHT
import NonPeriods.Proofs.C02_ConnectedFiberDescent
import NonPeriods.Proofs.C03_ThreeTierClassification
import NonPeriods.Proofs.C04_NonPeriodicityPiAndRoots
import NonPeriods.Proofs.C05_PeterWeylWanDegree
import NonPeriods.Proofs.C06_AdjointWeightSeparation
import NonPeriods.Proofs.C07_PeriodFieldTower
import NonPeriods.Proofs.C08_KugaSatoNormalizations
import NonPeriods.Proofs.C09_FullMonodromyAndGPC
import NonPeriods.Proofs.C10_DeltaAndCriticalLValues
import NonPeriods.Proofs.C11_PeterssonSym2RankinSelberg
import NonPeriods.Proofs.C12_HodgeTensorNormality
import NonPeriods.Proofs.C13_CmModularTori
import NonPeriods.Proofs.C14_JointCmNonCmFiberProduct
import NonPeriods.Proofs.C15_CompleteKugaSatoCohomology
import NonPeriods.Proofs.C16_NonVacuityWitnesses
import NonPeriods.Proofs.Phase2Upgrades

/-!
# Phase-2 Linked Solution Statements for Non-Periodicity, Wan Volume Degrees, and Modular Period Transcendence

All 16 proved Phase-2 target declarations (`c01`–`c16`), matching `Challenge.lean`
definitionally with zero placeholders and strictly standard Lean foundations.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal MeasureTheory

namespace NonPeriods

/-- **C01 (Propositions 2.1 & 2.2 — SNC Line-Bundle Suspension Steps 1–5 & Hodge–Tate Interval).** -/
theorem c01_snc_suspension_and_ht_interval :
    (∀ (R : Type*) [Ring R] (c : ℕ) (e : Fin c → R),
      (∀ i, e i * e i = e i) → (∀ i j, e i * e j = e j * e i) →
      let ε : R := ((List.finRange c).map (fun j => 1 - e j)).prod
      ε * ε = ε ∧ (∀ i, ε * e i = 0) ∧ (∀ (i : Fin c) (x : R), e i * x = x → ε * x = 0)) ∧
    (∀ a n r q p' : ℕ, r + q ≤ min a n → p' ≤ min (a - r - q) (n - r - q) →
      q ≤ p' + q ∧ p' + q ≤ min (a - r) (n - r) ∧ p' + q ≤ min a n ∧ p' + q ≤ n) ∧
    (∀ (K : Type*) [CommRing K] (m k : ℕ),
      Nonempty ((MvPolynomial (Deep.SuspAmbVar m k) K ⧸ Deep.suspIdeal K m k) ≃ₐ[K]
        MvPolynomial (Deep.SuspFreeVar m k) K)) ∧
    (∀ (R A B C D : Type*) [Ring R]
      [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
      (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D),
      LinearMap.range f = LinearMap.ker g → LinearMap.range g = LinearMap.ker h →
      ∀ (εA : A →ₗ[R] A) (εB : B →ₗ[R] B) (εC : C →ₗ[R] C) (εD : D →ₗ[R] D),
      εB.comp εB = εB → εC.comp εC = εC →
      εB.comp f = f.comp εA → εC.comp g = g.comp εB → εD.comp h = h.comp εC →
      εA = 0 → εD = 0 → Nonempty (LinearMap.range εB ≃ₗ[R] LinearMap.range εC)) ∧
    (∀ (F H₀ H₁ : Type*) [Field F] [AddCommGroup H₀] [AddCommGroup H₁]
      [Module F H₀] [Module F H₁] (c : ℕ),
      (∀ (m : Fin c) (I : { I : Finset (Fin c) // m ∉ I }),
        (insertPair m I).1 = insert m I.1 ∧ ((insertPair m I).1.erase m).card = I.1.card) ∧
      tensorComplement F c (degreeZero F H₀ H₁) = PiTensorProduct.map (fun _ => degreeOne F H₀ H₁) ∧
      (∀ x : Fin c → H₀ × H₁, (∀ j, (x j).1 = 0) →
        tensorComplement F c (degreeZero F H₀ H₁) (PiTensorProduct.tprod F x) =
          PiTensorProduct.tprod F x) ∧
      (∀ x : Fin c → H₀ × H₁, (∃ j, (x j).2 = 0) →
        tensorComplement F c (degreeZero F H₀ H₁) (PiTensorProduct.tprod F x) = 0)) :=
  ⟨c01_snc_suspension_and_ht_interval_proved.1,
   c01_snc_suspension_and_ht_interval_proved.{0}.2,
   fun K _ m k => ⟨Deep.prop_2_1_step1_coord_elim K m k⟩,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g h hAB hBC εA εB εC εD hεB hεC hf hg hh hA0 hD0 =>
     ⟨Deep.prop_2_1_step3_idempotent_iso f g h hAB hBC εA εB εC εD hεB hεC hf hg hh hA0 hD0⟩,
   fun F H₀ H₁ _ _ _ _ _ c => prop_2_1_acyclic_pairing_and_kunneth F H₀ H₁ c⟩

/-- **C02 (Lemmas 3.2 & 3.3 — Connected-Kernel Group Criterion, Geometric Integrality, Concrete `CoordH` UFD Cell, Galois Scalar Descent, & Faithfully Flat Descent).** -/
theorem c02_connected_fiber_descent :
    (∀ (G H Q : Type*) [Group G] [Group H] [Group Q] (φ : G →* H) (sH : H →* Q)
      (D : Subgroup G),
      (∀ d ∈ D, φ d = 1 → d = 1) → (∀ g : G, sH (φ g) = 1 → g ∈ D) →
      φ.ker = ⊥) ∧
    (∀ (n : ℕ) (k : ℤ), (n : ℤ) * k = 1 → n = 1) ∧
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L]
      [IsDomain (TensorProduct K L (AlgebraicClosure K))] (F : L),
      IsAlgebraic K F → ∃! f : K, algebraMap K L f = F) ∧
    (∀ (K : Type*) [Field K] (r : ℕ) (d : Fin r → ℕ),
      Nonempty (CoordH.Cell K d ≃ₐ[K] CoordH.Chart K r) ∧
      UniqueFactorizationMonoid (CoordH.Chart K r) ∧
      IsDomain (CoordH K d)) ∧
    (∀ (k : Subfield ℂ) [IsAlgClosed k] (z : ℂ),
      (Set.range fun σ : ℂ ≃ₐ[k] ℂ => σ z).Finite → z ∈ k) ∧
    (∀ (k : Subfield ℂ) [IsAlgClosed k] (r : ℕ) (d : Fin r → ℕ)
      (L : Type*) [Field L] [Algebra (CoordH.FunctionField r) L]
      [IsDomain (TensorProduct (CoordH.FunctionField r) L (AlgebraicClosure (CoordH.FunctionField r)))]
      (Q : Polynomial (CoordH (↥k) d)), Q ≠ 0 →
      ∀ z : L, Polynomial.eval z (Polynomial.map ((algebraMap (CoordH.FunctionField r) L).comp (CoordH.value (↥k) d)) Q) = 0 →
      ∃! x : CoordH.FunctionField r,
        algebraMap (CoordH.FunctionField r) L x = z ∧
        Polynomial.eval x (Polynomial.map (CoordH.value (↥k) d) Q) = 0 ∧
        ∃ a b : CoordH (↥k) d, b ≠ 0 ∧ CoordH.value (↥k) d a / CoordH.value (↥k) d b = x) ∧
    (∀ (k : Subfield ℂ) [IsAlgClosed k] (r : ℕ) (d : Fin r → ℕ)
      (B : Type*) [CommRing B] [Algebra (CoordH ℂ d) B] [Module.FaithfullyFlat (CoordH ℂ d) B]
      (Q : Polynomial (CoordH (↥k) d)), Q ≠ 0 →
      ∀ (x : CoordH.FunctionField r),
      Polynomial.eval x (Polynomial.map (CoordH.value (↥k) d) Q) = 0 →
      ∀ (a b : CoordH ℂ d), b ≠ 0 → CoordH.value ℂ d a / CoordH.value ℂ d b = x →
      algebraMap (CoordH ℂ d) B b ∣ algebraMap (CoordH ℂ d) B a →
      ∃ c : CoordH (↥k) d, CoordH.value (↥k) d c = x) ∧
    (∀ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
      (a b : R), (∃ s : S, algebraMap R S a = algebraMap R S b * s) → ∃ r : R, a = b * r) :=
  ⟨c02_connected_fiber_descent_proved.{_, _, _, 0, 0, 0, 0}.1,
   c02_connected_fiber_descent_proved.{0, 0, 0, 0, 0, 0, 0}.2.1,
   fun K L _ _ _ _ F hF => by
     rcases relAlgClosed_of_tensor_algClosure_isDomain K L F hF with ⟨f, hf⟩
     exact ⟨f, hf, fun f' hf' => (algebraMap K L).injective (hf'.trans hf.symm)⟩,
   fun K _ r d => ⟨⟨coordH_ufd_cell_equiv K d⟩, CoordH.chart_ufd K r, CoordH.domain K d⟩,
   fun k _ z hfin => mem_of_finite_algEquiv_orbit k hfin,
   fun _ _ _ _ _ _ _ _ _ hQ _ hz => CoordH.pullback_descent hQ hz,
   fun _ _ _ _ _ _ _ _ _ hQ _ hx _ _ hb he hreg => CoordH.regular_of_pullback hQ hx hb he hreg,
   c02_connected_fiber_descent_proved.{0, 0, 0, 0, 0, _, _}.2.2.2⟩

/-- **C03 (Theorem 1 & Theorem 4.3 — Three-Tier Period Classification in `K^alg`, Finite & Infinite).** -/
theorem c03_three_tier_period_classification :
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (r : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ),
      OrbitDescentDataP2 k env d A →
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
        (modularRing k A : Set ℂ))) :=
  ⟨c03_p2_finite, c03_three_tier_period_classification_proved.2⟩

/-- **C04 (Corollary 4.4 — Unconditional Lindemann `Transcendental Q̄ π`, Non-Periodicity of `1/π`, `π^{u/v}`, `√π`, `1/(1+π)`, & Exact Volume `π^n`).** -/
theorem c04_non_periodicity_pi_roots_and_volume :
    (∀ (k : Subfield ℂ) (x : ℂ), Transcendental k x →
      (∀ n : ℕ, 1 ≤ n → x⁻¹ ^ n ∉ Algebra.adjoin k ({x} : Set ℂ)) ∧
      ((1 + x)⁻¹ ∉ Algebra.adjoin k ({x, x⁻¹} : Set ℂ)) ∧
      (∀ (u : ℤ) (v : ℕ), 2 ≤ v → ¬ ((v : ℤ) ∣ u) →
        ∀ z : ℂ, z ^ v = x ^ u → z ∉ IntermediateField.adjoin k ({x} : Set ℂ))) ∧
    (Transcendental ℚ (Real.pi : ℂ) ∧
      ∀ (k : Subfield ℂ), (∀ x ∈ k, IsAlgebraic ℚ x) → Transcendental k (Real.pi : ℂ)) ∧
    (∀ n : ℕ, IsCompact (piPowRegion n) ∧
      MeasureTheory.volume (piPowRegion n) = ENNReal.ofReal (Real.pi ^ n)) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k),
      Complex.I ∈ k →
      OrbitDescentDataP2 k env Fin.elim0 Fin.elim0 →
      Transcendental k (Real.pi : ℂ) ∧
      ((Real.pi : ℂ)⁻¹ ∉ env.P) ∧
      (∀ n : ℕ, 1 ≤ n → (Real.pi : ℂ)⁻¹ ^ n ∉ env.P) ∧
      ((1 + (Real.pi : ℂ))⁻¹ ∉ env.P_ext) ∧
      (∀ (u : ℤ) (v : ℕ), 2 ≤ v → ¬ ((v : ℤ) ∣ u) →
        ∀ z : ℂ, z ^ v = (Real.pi : ℂ) ^ u → z ∉ env.FracP) ∧
      (((Real.sqrt Real.pi : ℝ) : ℂ) ∉ env.FracP) ∧
      (∀ n : ℕ, env.degWan ((Real.pi : ℂ) ^ n) = n + 1)) :=
  ⟨c04_non_periodicity_pi_roots_and_volume_proved.1,
   ⟨transcendental_pi_over_rat, transcendental_pi_over_algClosure⟩,
   c04_non_periodicity_pi_roots_and_volume_proved.2.1,
   c04_p2_env⟩

/-- **C05 (Lemmas 3.1, 4.1, 4.2 & Theorem 2 — Tonelli, Right-Translation Weights, Čech/Fubini/Viu-Sos Volume Assembly, & Exact Wan Degrees).** -/
theorem c05_peter_weyl_exact_wan_degree :
    (∀ (r : ℕ) (d : Fin r → ℕ) (w : PWWeight r),
      w.b ∈ IrrepWeights d w ∧
      DWeight d w ∈ IrrepWeights d w ∧
      (∀ μ ∈ IrrepWeights d w, w.b ≤ μ ∧ μ ≤ DWeight d w) ∧
      (∀ m : ℕ, (∀ μ ∈ IrrepWeights d w, 0 ≤ μ ∧ μ ≤ (m : ℤ) - 1) ↔
        (0 ≤ w.b ∧ DWeight d w ≤ (m : ℤ) - 1))) ∧
    ((∀ (G K V : Type*) [Monoid G] [CommSemiring K] [AddCommMonoid V] [Module K V]
        (ρ : G →* Module.End K V) (e : V →ₗ[K] K) (h : G) (v : V),
        rightTranslate h (matrixCoeff ρ e v) = matrixCoeff ρ e (ρ h v)) ∧
      (∀ (G H K : Type*) [Group G] [Group H] [CommSemiring K]
        (φ : G →* H) (x : H) (f : H → K) (h g : G),
        rightTranslate (K := K) h (fun u => f (φ u * x)) g =
          rightTranslate (K := K) (x⁻¹ * φ h * x) f (φ g * x)) ∧
      (∀ (K M W : Type*) [Field K] [CharZero K] [AddCommGroup M] [Module K M]
        [AddCommGroup W] [Module K W] (δM : Module.End K M) (δW : Module.End K W)
        (ms : List ℤ), (∀ x : M, shiftProd δM ms x = 0) →
        ∀ (S : Submodule K M) (hS : ∀ x ∈ S, δM x ∈ S) (π : S →ₗ[K] W),
        Function.Surjective π → (∀ x : S, π ⟨δM x.1, hS x.1 x.2⟩ = δW (π x)) →
        ∀ (μ : ℤ) (w : W), w ≠ 0 → δW w = (μ : K) • w → μ ∈ ms)) ∧
    ((∀ (m : ℕ) (S : Set ((Fin m → ℝ) × ℝ)), MeasurableSet S → volume S < ⊤ →
        (∀ᵐ x : Fin m → ℝ, fiberLength S x < ⊤) ∧
        (∀ x : Fin m → ℝ, 0 ≤ fiberLengthReal S x) ∧
        MeasureTheory.Integrable (fiberLengthReal S) volume ∧
        (∫ x : Fin m → ℝ, fiberLengthReal S x) = (volume S).toReal) ∧
      (∀ (α : Type*) (i₀ : α),
        (∀ x : (Fin 1 → α) →₀ ℤ, Deep.cechAug α x = 0 → x ∈ LinearMap.range (Deep.cechDiff α 0)) ∧
        (∀ (p : ℕ) (x : (Fin (p + 2) → α) →₀ ℤ),
          Deep.cechDiff α (p + 1) (Deep.cechCone α i₀ (p + 1) x) +
          Deep.cechCone α i₀ p (Deep.cechDiff α p x) = x)) ∧
      (∀ (d₁ d₂ : ℕ) (Ω₁ : Set (Fin d₁ → ℝ)) (Ω₂ : Set (Fin d₂ → ℝ))
        (f : (Fin d₁ → ℝ) → ℝ) (g : (Fin d₂ → ℝ) → ℝ),
        (∫ x in Ω₁, f x) * (∫ y in Ω₂, g y) = ∫ p in Ω₁ ×ˢ Ω₂, f p.1 * g p.2) ∧
      (∀ (d k : ℕ) (Ω : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ),
        (∫ p in Ω ×ˢ unitCube k, f p.1) = ∫ x in Ω, f x) ∧
      (∀ (D : ℕ) (Ω : Set (Fin D → ℝ)) (f : (Fin D → ℝ) → ℝ) (M : ℝ),
        MeasurableSet Ω → Bornology.IsBounded Ω → Measurable f →
        (∀ x ∈ Ω, 0 ≤ f x) → (∀ x ∈ Ω, f x ≤ M) →
        MeasurableSet (subgraphSet Ω f) ∧ Bornology.IsBounded (subgraphSet Ω f) ∧
          volume (subgraphSet Ω f) = ENNReal.ofReal (∫ x in Ω, f x)) ∧
      (∀ (D n : ℕ), 0 < D → ∀ (E : Fin n → Set (Fin D → ℝ)),
        (∀ i, MeasurableSet (E i)) → (∀ i, Bornology.IsBounded (E i)) →
        ∃ v : Fin n → (Fin D → ℚ),
          Pairwise (fun i j => Disjoint (ratTranslate (v i) '' (E i)) (ratTranslate (v j) '' (E j))) ∧
          MeasurableSet (⋃ i : Fin n, ratTranslate (v i) '' (E i)) ∧
          Bornology.IsBounded (⋃ i : Fin n, ratTranslate (v i) '' (E i)) ∧
          volume (⋃ i : Fin n, ratTranslate (v i) '' (E i)) = ∑ i : Fin n, volume (E i)) ∧
      (∀ (D : ℕ) (A B : Set (Fin D → ℝ)),
        MeasurableSet A → MeasurableSet B → Bornology.IsBounded A → Bornology.IsBounded B →
        volume (frontier A) = 0 → volume (frontier B) = 0 → volume B < volume A →
        ∃ (k : ℕ) (S : Finset (Fin D → ℤ)) (v : (Fin D → ℤ) → (Fin D → ℚ)),
          let U : Set (Fin D → ℝ) := ⋃ c ∈ S, ratTranslate (v c) '' (B ∩ dyadicCube D k c)
          let C : Set (Fin D → ℝ) := A \ U
          (B ⊆ ⋃ c ∈ S, dyadicCube D k c) ∧
          (∀ c ∈ S, ratTranslate (v c) '' (B ∩ dyadicCube D k c) ⊆ A) ∧
          (S : Set (Fin D → ℤ)).PairwiseDisjoint
            (fun c => ratTranslate (v c) '' (B ∩ dyadicCube D k c)) ∧
          C ⊆ A ∧ MeasurableSet C ∧ Bornology.IsBounded C ∧
          volume C = volume A - volume B)) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (r : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ)
      (pw : ModularPeterWeylDataP2 k env d A),
      (∀ z ∈ modularExtRing k A, z ∈ env.P ↔ ∀ w ∈ pw.occurring z, 0 ≤ w.b) ∧
      (∀ z (hz : z ∈ modularExtRing k A) (hz0 : z ≠ 0), z ∈ env.P →
        let hne := pw.occurring_nonempty hz hz0
        (env.degWan z : ℤ) = 1 + (pw.occurring z).sup' hne (DWeight d) ∧
        pw.polyCostPred z ((pw.occurring z).sup' hne (DWeight d)).toNat ∧
        (∀ C : ℕ, pw.polyCostPred z C →
          ((pw.occurring z).sup' hne (DWeight d)).toNat ≤ C)) ∧
      (∀ (i : Fin r) (p q : Fin 2), A i p q ≠ 0 →
        A i p q ∈ env.P ∧ env.degWan (A i p q) = d i + 1)) :=
  ⟨c05_peter_weyl_exact_wan_degree_proved.1,
   ⟨fun _ _ _ _ _ _ _ ρ e h v => matrixCoeff_intertwines_rightTranslate ρ e h v,
    fun _ _ _ _ _ _ φ x f h g => pullback_rightTranslate_conj φ x f h g,
    fun _ _ _ _ _ _ _ _ _ δM δW ms hann S hS π hsurj heq μ w hw heig =>
      eigenvalue_mem_of_subquotient_annihilated δM δW ms hann S hS π hsurj heq μ w hw heig⟩,
   ⟨fun _ _ hS hfin => tonelli_fiber_length_projection hS hfin,
    fun α i₀ => Deep.lemma_4_2_cech_simplex_exact α i₀,
    fun _ _ _ _ f g => fubini_product_integral f g,
    fun _ _ Ω f => unit_interval_padding_integral Ω f,
    fun _ _ _ _ hΩm hΩb hfm hfn hfl => subgraph_volume_eq_ofReal_integral hΩm hΩb hfm hfn hfl,
    fun _ _ hD E hm hb => disjoint_rational_translation_assembly hD E hm hb,
    fun _ _ _ hAm hBm hAb hBb hAfr hBfr hvol =>
      viu_sos_cube_subtraction hAm hBm hAb hBb hAfr hBfr hvol⟩,
   c05_p2_pw⟩

/-- **C06 (Proposition 4.5 & Theorem 7.1 — `𝔰𝔩₂` Simplicity, Unconditional Lie Weight Obstruction, & Uniform Separation from `K_low`).** -/
theorem c06_adjoint_weight_separation_and_low_dim :
    (∀ (d_min d_i : ℕ) (lo hi : ℤ), 1 ≤ d_min → d_min ≤ d_i → hi - lo ≤ (d_min : ℤ) - 1 →
      (∀ m ∈ EndWeights lo hi, 1 - (d_min : ℤ) ≤ m ∧ m ≤ (d_min : ℤ) - 1) ∧
      (d_i : ℤ) ∈ AdjointSL2Weights d_i ∧ -(d_i : ℤ) ∈ AdjointSL2Weights d_i ∧
      (d_i : ℤ) ∉ EndWeights lo hi ∧ -(d_i : ℤ) ∉ EndWeights lo hi) ∧
    (∀ d_min : ℕ, 2 ≤ d_min →
      ((d_min : ℤ) - 1) - 0 ≤ (d_min : ℤ) - 1 ∧ (1 : ℤ) - 0 ≤ (d_min : ℤ) - 1) ∧
    (∀ (K : Type*) [Field K] [CharZero K],
      LieAlgebra.IsSimple K (sl2 K) ∧
      ∀ (r : ℕ) (I : LieIdeal K (Fin r → sl2 K)) (i : Fin r),
        sl2Factor i ≤ I ∨ ∀ x ∈ I, x i = 0) ∧
    (∀ (k : Subfield ℂ) (L : IntermediateField k ℂ) (r d_min : ℕ) (d : Fin r → ℕ)
      (A : Fin r → Mat2 ℂ) (h : AdjointSeparationDataP2 k L d_min d A),
      (∀ i : Fin r, sl2Factor i ≤ LieIdeal.map h.πH h.π₀.ker) ∧
      Algebra.trdeg L (IntermediateField.adjoin L (matEntries A)) = (3 * r : Cardinal)) :=
  ⟨c06_adjoint_weight_separation_and_low_dim_proved.1,
   c06_adjoint_weight_separation_and_low_dim_proved.2.1,
   fun _ _ _ => ⟨sl2_isSimple, fun _ I i => pi_sl2_ideal_factor_dichotomy I i⟩,
   c06_p2_sep⟩

/-- **C07 (Theorem 3 & Theorem 4.6 — Strict Infinite-Transcendence Period Field Tower).** -/
theorem c07_period_field_tower_infinite_trdeg :
    (∀ (M : Mat2 ℂ) (n : ℕ) (v : Fin 2 → ℂ),
      Matrix.det M = 1 → 1 ≤ n → M ^ n = 1 → v ≠ 0 → Matrix.mulVec M v = v → M = 1) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (m : ℕ),
      TowerNewformSupplyP2 k env m →
      (h_le : env.towerField (m - 1) ≤ env.towerField m) →
      letI : Algebra (env.towerField (m - 1)) (env.towerField m) :=
        (IntermediateField.inclusion h_le).toAlgebra
      Cardinal.aleph0 ≤ Algebra.trdeg (env.towerField (m - 1)) (env.towerField m)) :=
  ⟨c07_period_field_tower_infinite_trdeg_proved.1, c07_p2_tower⟩

/-- **C08 (Propositions 5.1 & 5.2 — Actual Mathlib `ModularForm.L` Mellin Normalization, Nebentypus Dichotomy & Petersson Pairing).** -/
theorem c08_kuga_sato_normalizations_and_petersson :
    (∀ {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} (hk : 0 < k)
      {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ k] (f : F)
      (d j : ℕ), 1 ≤ j → j ≤ d →
      tPi ^ d * Complex.I ^ j *
        mellin (fun y : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * (y : ℂ)))) (j : ℂ) =
        (-1 : ℂ) ^ j * (Nat.factorial (j - 1) : ℂ) * tPi ^ (d - j) *
          ModularForm.L hk f (j : ℂ)) ∧
    (∀ d j : ℕ, 1 ≤ j → j ≤ d →
      tPi ^ d * Complex.I ^ j * ((2 * (Real.pi : ℂ)) ^ j)⁻¹ =
        (-1 : ℂ) ^ j * tPi ^ (d - j)) ∧
    (∀ (a ε : ℕ → ℂ),
      (∀ p, starRingEnd ℂ (a p) = a p) → (∀ p, ε p ≠ 0) →
      (∀ p, starRingEnd ℂ (a p) = (ε p)⁻¹ * a p) →
      (∀ p, ε p = 1) ∨ ((∃ p, ε p ≠ 1) ∧ ∀ p, a p = ε p * a p)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] (Q : V →ₗ[ℂ] V →ₗ[ℂ] ℂ),
      (∀ u v, Q u v = - Q v u) →
      ∀ (e_p e_m : V) (ω_p ω_m : ℂ),
        Q (ω_p • e_p + ω_m • e_m) (ω_p • e_p - ω_m • e_m) =
          (-2 : ℂ) * Q e_p e_m * (ω_p * ω_m)) ∧
    (∀ (k : Subfield ℂ) (d : ℕ) (A : Mat2 ℂ) (norm : ModularNormalizationData k d A)
      (j : ℕ), 1 ≤ j → j + 1 ≤ d → norm.Lval j ≠ 0 →
      ∃ α β : k, (α ≠ 0 ∨ β ≠ 0) ∧
        norm.Lval j = tPi ^ (-((d - j : ℕ) : ℤ)) * ((α : ℂ) * A 0 0 + (β : ℂ) * A 1 0) ∧
        -((d - j : ℕ) : ℤ) ≤ -1) :=
  ⟨fun {_} _ {_} hk {_} _ _ f d j hj1 hjd => modular_mellin_normalization hk f d j hj1 hjd,
   c08_kuga_sato_normalizations_and_petersson_proved.{0}.1,
   c08_kuga_sato_normalizations_and_petersson_proved.{0}.2.1,
   c08_kuga_sato_normalizations_and_petersson_proved.2.2.1,
   c08_kuga_sato_normalizations_and_petersson_proved.{0}.2.2.2⟩

/-- **C09 (Theorems 5.3 & 5.4 — Twisting Operator, Step A Index-Two & Trace Self-Twist, Step B Ribet–Goursat & Schur Extraction, & Modular GPC).** -/
theorem c09_full_monodromy_and_modular_gpc :
    (∀ (A K V : Type*) [CommGroup A] [Field K] [AddCommGroup V] [Module K V]
      (χ : A →* Kˣ) (p : A) (T : Module.End K V),
      (componentShiftOp p⁻¹ T).comp (twistMulOp χ) =
        ((χ p : Kˣ) : K) • ((twistMulOp χ).comp (componentShiftOp p⁻¹ T))) ∧
    (∀ (K G V : Type*) [Field K] [Group G] [AddCommGroup V] [Module K V]
      (ρ : Representation K G V), Module.finrank K V = 2 →
      ∀ (N : Subgroup G) [N.Normal] (L : Submodule K V), Module.finrank K ↥L = 1 →
      ∀ (χ : ↥N →* Kˣ), (∀ (n : ↥N), ∀ x ∈ L, (ρ ↑n) x = ↑(χ n) • x) →
      ∀ (γ : G) (n : ↥N), χ n ≠ χ ⟨γ⁻¹ * ↑n * γ, Subgroup.Normal.conj_mem' inferInstance n.1 n.2 γ⟩ →
      (-1 : K) ≠ 1 →
      IsCompl L (translateLine ρ γ L) ∧
        (lineStabilizer ρ L).index = 2 ∧
        (∀ g ∉ lineStabilizer ρ L, (LinearMap.trace K V) (ρ g) = 0) ∧
        ∃ η : G →* Kˣ, η.ker = lineStabilizer ρ L ∧ (∀ g : G, (η g : K) ^ 2 = 1) ∧
          ∀ g : G, (LinearMap.trace K V) (ρ g) = (η g : K) * (LinearMap.trace K V) (ρ g)) ∧
    (∀ (N : ℝ) (d h : ℕ), 2 ≤ N → 1 ≤ d → (h = 0 ∨ h = d) →
      N ^ (h : ℝ) ≠ N ^ ((d : ℝ) / 2)) ∧
    (∀ (K : Type*) [Field K] [CharZero K] (r : ℕ) (𝔤 : LieSubalgebra K (Fin r → sl2 K)),
      (∀ i : Fin r, Function.Surjective (fun x : 𝔤 => x.1 i)) →
      𝔤 = ⊤ ∨ ∃ (i j : Fin r), i ≠ j ∧ ∃ θ : sl2 K ≃ₗ⁅K⁆ sl2 K, ∀ x ∈ 𝔤, x j = θ (x i)) ∧
    (∀ (K G V W : Type*) [Field K] [Group G] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] (ρ : Representation K G V) (σ : Representation K G W)
      (N : Subgroup G) [N.Normal] [IsAlgClosed K] [FiniteDimensional K V]
      [(restrictTo ρ N).IsIrreducible],
      (restrictTo ρ N).Equiv (restrictTo σ N) →
      Module.finrank K ((restrictTo ρ N).IntertwiningMap (restrictTo σ N)) = 1 ∧
        ∃ χ : G →* Kˣ, N ≤ χ.ker ∧ (∀ g : G, χ g ^ N.index = 1) ∧
          (∀ (g : G) (f : (restrictTo ρ N).IntertwiningMap (restrictTo σ N)),
            ((ρ.linHom σ) g) f.toLinearMap = (χ g : K) • f.toLinearMap) ∧
          Nonempty ((ρ.tprod (characterLine χ)).Equiv σ)) ∧
    (∀ (d_i d_j : ℕ) (h : ℤ), 1 ≤ d_i → 1 ≤ d_j →
      ({(0 : ℤ), (d_j : ℤ)} : Set ℤ) = {h, (d_i : ℤ) + h} → d_i = d_j ∧ h = 0) ∧
    (∀ (k : Subfield ℂ) (R : ℕ) (d : Fin R → ℕ) (A : Fin R → Mat2 ℂ)
      (gpc : ModularGPCData k R d A),
      (∀ ℓ : ℕ, Nat.Prime ℓ → gpc.dimG ℓ = 1 + 3 * R) ∧
      Algebra.trdeg k gpc.periodFieldU = (1 + 3 * R : Cardinal) ∧
      Algebra.trdeg k (modularField k A) = (1 + 3 * R : Cardinal)) :=
  ⟨fun _ _ _ _ _ _ _ χ p T => componentShiftOp_inv_comp_twistMulOp χ p T,
   fun _ _ _ _ _ _ _ ρ hv N _ L hl χ hχ γ n hm hne =>
     thm_5_3_stepA_of_moved_character ρ hv N L hl χ hχ γ n hm hne,
   c09_full_monodromy_and_modular_gpc_proved.1,
   fun _ _ _ _ 𝔤 h1 => ribet_goursat_sl2_dichotomy 𝔤 h1,
   fun _ _ _ _ _ _ _ _ _ _ ρ σ N _ _ _ _ e =>
     thm_5_3_stepB_schur_character_extraction ρ σ N e,
   c09_full_monodromy_and_modular_gpc_proved.2.1,
   c09_full_monodromy_and_modular_gpc_proved.2.2⟩

/-- **C10 (Corollary 5.5 & Theorem 7.2 — Actual Mathlib `Δ` Infinite-Product Positivity, Unconditional `L(Δ, m) > 0`, & Complete `L(Δ, m)` Classification).** -/
theorem c10_ramanujan_delta_and_raw_critical_l_values :
    ((∀ y : ℝ, 0 < y →
        0 < (ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * (y : ℂ)))).re ∧
        (ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * (y : ℂ)))).im = 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        0 < (ModularForm.L deltaWeightPos CuspForm.discriminant (m : ℂ)).re ∧
        (ModularForm.L deltaWeightPos CuspForm.discriminant (m : ℂ)).im = 0 ∧
        ModularForm.L deltaWeightPos CuspForm.discriminant (m : ℂ) ≠ 0)) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (r : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ)
      (_orbit : OrbitDescentDataP2 k env d A) (i : Fin r)
      (norm : ModularNormalizationData k (d i) (A i)),
      2 ≤ d i → ∀ j : ℕ, 1 ≤ j → j ≤ d i → norm.Lval j ≠ 0 →
      (tPi ^ (d i - j) * norm.Lval j ∈ env.P ∧
        env.degWan (tPi ^ (d i - j) * norm.Lval j) = d i + 1) ∧
      (j ≤ d i - 1 → norm.Lval j ∉ env.P)) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (A : Fin 1 → Mat2 ℂ)
      (Δ : RamanujanDeltaDataP2 k env A),
      let S4 : Set ℂ := {(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2, A 0 0 1}
      let S3 : Set ℂ := {(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2}
      IntermediateField.adjoin k S4 = modularField k A ∧
      Algebra.trdeg k (IntermediateField.adjoin k S4) = 4 ∧
      AlgebraicIndependent k ![(Real.pi : ℂ), Δ.norm.Lval 1, Δ.norm.Lval 2, A 0 0 1] ∧
      Δ.norm.petersson ∈ IntermediateField.adjoin k S3 ∧
      Algebra.trdeg k (IntermediateField.adjoin k (insert Δ.norm.petersson S3)) = 3 ∧
      (∀ m : ℕ, 1 ≤ m → (Δ.norm.Lval m ∈ env.P ↔ 11 ≤ m)) ∧
      env.degWan (Δ.norm.Lval 11) = 12) :=
  ⟨⟨delta_ofComplex_imag_axis_pos, delta_L_pos_and_ne_zero⟩,
   c10_p2_critical,
   c10_p2_delta⟩

/-- **C11 (Corollary 5.6 — Concrete `CoordH` `Sym²` Isolation, Non-Effectiveness of Petersson Norms, & Folded Mutual Independence).** -/
theorem c11_petersson_sym2_and_rankin_selberg :
    (∀ B : Mat2 ℂ,
      let B' : Mat2 ℂ := Matrix.of (fun r c => B (1 - r) c)
      B' 0 0 * B' 1 0 = B 0 0 * B 1 0 ∧ Matrix.det B' = - Matrix.det B) ∧
    (∀ (K : Type*) [Field K] [CharZero K] (r : ℕ),
      AlgebraicIndependent K
        (Fin.cons (MvPolynomial.X (R := K) (none : Option (Fin r × Fin 3)))
          (fun i : Fin r =>
            MvPolynomial.X (R := K) (some (i, (0 : Fin 3))) *
            MvPolynomial.X (R := K) (some (i, (1 : Fin 3)))))) ∧
    (∀ (K : Type*) [Field K] [CharZero K] (r : ℕ) (d : Fin r → ℕ) (i : Fin r),
      (CoordH.tensorSpace K d i = CoordH.symSpace K d i ⊔ CoordH.detLine K d i ∧
        Disjoint (CoordH.symSpace K d i) (CoordH.detLine K d i)) ∧
      CoordH.weights (CoordH.symSpace K d i) = {0, (d i : ℤ), 2 * (d i : ℤ)} ∧
      Submodule.span K (Set.range fun g : ModularGroupH K d =>
        CoordH.right g (CoordH.block K d i 0 0 * CoordH.block K d i 1 0)) = CoordH.symSpace K d i ∧
      (∀ (g : ModularGroupH K d) (u v : CoordH K d),
        u ∈ CoordH.symSpace K d i → v ∈ CoordH.detLine K d i →
        CoordH.right g (CoordH.block K d i 0 0 * CoordH.block K d i 1 0) = u + v → v = 0)) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (r q : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ)
      (_orbit : OrbitDescentDataP2 k env d A)
      (_gpc : ModularGPCData k r d A)
      (norms : ∀ i : Fin r, RealCoeffPeterssonData k (d i) (A i)),
      Complex.I ∈ k →
      ∀ (sym2 : Fin r → ℂ) (rs : Fin q → ℂ) (dom : Fin q ↪ Fin r),
      (∀ i : Fin r, ∃ (c : k) (e : ℤ), c ≠ 0 ∧
        sym2 i = (c : ℂ) * (Real.pi : ℂ) ^ e * (norms i).petersson) →
      (∀ j : Fin q, ∃ (c : k) (e : ℤ), c ≠ 0 ∧
        rs j = (c : ℂ) * (Real.pi : ℂ) ^ e * (norms (dom j)).petersson) →
      (∀ i : Fin r,
        (norms i).petersson ∉ env.P ∧
        ((2 * (Real.pi : ℂ)) ^ (2 * d i) * (norms i).petersson ∈ env.P) ∧
        env.degWan ((2 * (Real.pi : ℂ)) ^ (2 * d i) * (norms i).petersson) = 1 + 2 * d i) ∧
      AlgebraicIndependent k (Fin.cons (Real.pi : ℂ) (fun i => (norms i).petersson)) ∧
      AlgebraicIndependent k (Fin.cons (Real.pi : ℂ) sym2) ∧
      AlgebraicIndependent k (Fin.cons (Real.pi : ℂ) rs)) :=
  ⟨c11_petersson_sym2_and_rankin_selberg_proved.{0}.1,
   c11_petersson_sym2_and_rankin_selberg_proved.2.1,
   fun K _ _ _ d i =>
     ⟨CoordH.tensor_split K d i, CoordH.sym_weights K d i, CoordH.sym_translates K d i,
      fun g _ _ hu hv he => CoordH.zero_det_component K d i g hu hv he⟩,
   fun k env r q d A orbit gpc norms hi sym2 rs dom hsym2 hrs =>
     c11_p2_folded k env r q d A orbit gpc norms hi sym2 rs dom hsym2 hrs⟩

/-- **C12 (Lemma 6.1, Theorem 6.2 & Theorem 4(1) — Hodge `(0,0)` Conjugation & `ℚ`-Descent, Lie-Ideal Rigidity, & Group-Rigidity Criteria).** -/
theorem c12_hodge_tensor_normality_and_full_mt :
    (∀ (T R ι : Type*) [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
      [AddCommGroup R] [Module ℚ R]
      (ev : Module.Dual ℚ T →ₗ[ℚ] R)
      (orbit : ι → TensorProduct ℚ ℂ T)
      (points : ι → Module.Dual ℂ (TensorProduct ℚ ℂ R)),
      (∀ y : TensorProduct ℚ ℂ R, (∀ i, points i y = 0) → y = 0) →
      (∀ (i : ι) (f : Module.Dual ℚ T),
        points i (1 ⊗ₜ[ℚ] ev f) = bettiDual (1 ⊗ₜ[ℚ] f) (orbit i)) →
      ∀ (F : Submodule ℂ (TensorProduct ℚ ℂ T)), (∀ i, orbit i ∈ F) →
      (Submodule.span ℂ (Set.range orbit)).dualAnnihilator =
        Submodule.map (bettiDual (T := T)).toLinearMap (Submodule.baseChange ℂ ev.ker) ∧
      Submodule.span ℂ (Set.range orbit) = Submodule.baseChange ℂ ev.ker.dualCoannihilator ∧
      Submodule.span ℂ (Set.range orbit) ≤ F ⊓ Submodule.map bettiConj F) ∧
    (∀ (Γ T : Type*) [Group Γ] [MulAction Γ T] (G : Subgroup Γ) (W : Set T),
      (∀ g ∈ G, ∀ v ∈ W, g • v ∈ W) →
      ∀ g ∈ G, ∀ m ∈ pointwiseStabilizer W, g * m * g⁻¹ ∈ pointwiseStabilizer W) ∧
    (∀ (K : Type*) [Field K] [CharZero K] (r : ℕ),
      letI : LieRing K := LieRing.ofAssociativeRing
      letI : LieAlgebra K K := LieAlgebra.ofAssociativeAlgebra
      ∀ (𝔫 : LieIdeal K (K × (Fin r → sl2 K))),
        (∃ x ∈ 𝔫, x.1 ≠ 0) → (∀ i : Fin r, ∃ x ∈ 𝔫, x.2 i ≠ 0) → 𝔫 = ⊤) ∧
    (∀ (K : Type*) [Field K] (M : GL2 K),
      (¬ ∃ c : K, M.1 = c • (1 : Mat2 K)) →
      ∃ S : GL2 K, Matrix.GeneralLinearGroup.det S = 1 ∧ M * S * M⁻¹ * S⁻¹ ≠ 1) ∧
    (∀ (K : Type*) [Field K] (r : ℕ) (d : Fin r → ℕ) (N : Subgroup (ModularGroupH K d)),
      (∀ p : ModularGroupH K d, p.1 ∈ SL2Prod K r → p ∈ N) →
      (∀ s : Kˣ, ∃ p ∈ N, sProj K d p = s) →
      N = ⊤) :=
  ⟨fun _ _ _ _ _ _ _ _ ev orbit points hsep hag F hF =>
     lemma_6_1_hodge_conjugation_and_descent ev orbit points hsep hag F hF,
   c12_hodge_tensor_normality_and_full_mt_proved.{_, _, 0, 0}.1,
   fun _ _ _ _ 𝔫 hT hS => thm_6_2_lie_ideal_rigidity 𝔫 hT hS,
   c12_hodge_tensor_normality_and_full_mt_proved.{0, 0, _, 0}.2.1,
   c12_hodge_tensor_normality_and_full_mt_proved.{0, 0, 0, _}.2.2⟩

/-- **C13 (Proposition 6.3 — Arbitrary-Weight CM Modular Blocks, `3-4-1` Nonvanishing at `s = 1`, & Generator-Based Torus Dimension `1 + |ℒ|`).** -/
theorem c13_cm_modular_tori_arbitrary_weights :
    (∀ (G : Type*) [Group G] (L : ℕ) (η : Fin L → (G →* ℚˣ)),
      (∀ i, η i ≠ 1) → Function.Injective η →
      LinearIndependent ℚ
        (fun j : Fin (L + 1) =>
          (fun g : G => ((Fin.cons (α := fun _ => G →* ℚˣ) (1 : G →* ℚˣ) η j g : ℚˣ) : ℚ))) ∧
      ((∀ i g, (η i g) ^ 2 = 1) →
        Submodule.span ℚ (Set.range (cmCocharacterVec η)) = ⊤ ∧
        Module.finrank ℚ (Submodule.span ℚ (Set.range (cmCocharacterVec η))) = 1 + L)) ∧
    (∀ (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
      (T : V →ₗ[F] V) (δ : F), (2 : F) ≠ 0 → δ ≠ 0 → T.comp T = (δ ^ 2) • LinearMap.id →
      let Pp : V →ₗ[F] V := (2⁻¹ : F) • (LinearMap.id + δ⁻¹ • T)
      let Pm : V →ₗ[F] V := (2⁻¹ : F) • (LinearMap.id - δ⁻¹ • T)
      Pp + Pm = LinearMap.id ∧ Pp.comp Pp = Pp ∧ Pm.comp Pm = Pm ∧
      Pp.comp Pm = 0 ∧ T.comp Pp = δ • Pp ∧ T.comp Pm = (-δ) • Pm) ∧
    ((∀ θ : ℝ, 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)) ∧
      (∀ (ζ : ℝ → ℝ) (L₁ L₂ : ℝ → ℂ) (c : ℂ),
        HasDerivAt L₁ c 1 →
        (∀ s ∈ Set.Ioo (1 : ℝ) 2, 0 ≤ ζ s) →
        (∀ s ∈ Set.Ioo (1 : ℝ) 2, 1 ≤ (ζ s) ^ 3 * ‖L₁ s‖ ^ 4 * ‖L₂ s‖) →
        (∃ C₁ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) 2, (s - 1) * ζ s ≤ C₁) →
        (∃ C₂ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) 2, ‖L₂ s‖ ≤ C₂) →
        L₁ 1 ≠ 0)) ∧
    (∀ (k : Subfield ℂ) (P_V : IntermediateField k ℂ) (G : Type*) [Group G] (L : ℕ)
      (η : Fin L → (G →* ℚˣ)), (∀ i, η i ≠ 1) → Function.Injective η →
      (∀ i g, (η i g) ^ 2 = 1) →
      ∀ (Ω : Fin L → ℂ), P_V ≤ IntermediateField.adjoin k (insert tPi (Set.range Ω)) →
      ∀ (dimG : ℕ → ℕ),
      (∀ ℓ, Nat.Prime ℓ →
        dimG ℓ = Module.finrank ℚ (Submodule.span ℚ (Set.range (cmCocharacterVec η)))) →
      (dimG 2 : Cardinal) ≤ Algebra.trdeg k P_V →
      Algebra.trdeg k P_V =
        (Module.finrank ℚ (Submodule.span ℚ (Set.range (cmCocharacterVec η))) : Cardinal) ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range (cmCocharacterVec η))) = 1 + L) :=
  ⟨fun G _ L η hne hinj =>
     ⟨c13_cm_modular_tori_arbitrary_weights_proved.{_, 0, 0}.1 G L η hne hinj,
      fun hquad => cm_hodge_cocharacter_torus_rank η hne hinj hquad⟩,
   c13_cm_modular_tori_arbitrary_weights_proved.{0, _, _}.2.1,
   ⟨c13_cm_modular_tori_arbitrary_weights_proved.{0, 0, 0}.2.2.1,
    fun ζ L₁ L₂ c hd hnn h341 hp hb => cm_d2_nonvanishing_at_one ζ L₁ L₂ c hd hnn h341 hp hb⟩,
   fun k P_V G _ L η hne hinj hquad Ω hgen dimG hdimG hge =>
     c13_p2_assembly k P_V G L η hne hinj hquad Ω hgen dimG hdimG hge⟩

/-- **C14 (Corollary 6.4 & Theorem 5(1) — Joint CM + Non-CM Fiber Product & Generator-Based Exact Dimension).** -/
theorem c14_joint_cm_noncm_fiber_product :
    (∀ (T H Q : Type*) [Group T] [Group H] [Group Q]
      (pT : T →* Q) (pH : H →* Q) (G : Subgroup (T × H)),
      G ≤ GroupFiberProduct pT pH →
      (∀ t : T, ∃ h : H, (t, h) ∈ G) →
      (∀ h : H, pH h = 1 → ((1 : T), h) ∈ G) →
      G = GroupFiberProduct pT pH) ∧
    (∀ (k : Subfield ℂ) (P_V : IntermediateField k ℂ) (L R_nc : ℕ)
      (Ω : Fin L → ℂ) (d : Fin R_nc → ℕ) (A : Fin R_nc → Mat2 ℂ),
      (∀ i : Fin R_nc, (A i).det = tPi ^ (d i)) →
      P_V ≤ IntermediateField.adjoin k (insert tPi (Set.range Ω ∪ matEntries A)) →
      ∀ (dimG : ℕ → ℕ) (dimMT : ℕ),
      (∀ ℓ, Nat.Prime ℓ → dimG ℓ = dimMT) →
      dimMT = (1 + L) + (1 + 3 * R_nc) - 1 →
      (dimG 2 : Cardinal) ≤ Algebra.trdeg k P_V →
      Algebra.trdeg k P_V = (dimMT : Cardinal) ∧ dimMT = 1 + L + 3 * R_nc) :=
  ⟨c14_joint_cm_noncm_fiber_product_proved.1, c14_p2_assembly⟩

/-- **C15 (Theorem 6.5 & Theorem 5(2) — Complete Cohomology `H^*(X)` of Kuga–Sato Varieties).** -/
theorem c15_complete_kuga_sato_cohomology :
    (∀ e i : ℕ, i ≤ 2 * e →
      (2 * ((2 * e - i : ℕ) : ℤ) - 2 * (e : ℤ) = -(i : ℤ) ↔ i = 2 * e)) ∧
    (∀ (R M_c M M_o : Type*) [Ring R] [AddCommGroup M_c] [Module R M_c]
      [AddCommGroup M] [Module R M] [AddCommGroup M_o] [Module R M_o]
      (ι : M_c →ₗ[R] M) (res : M →ₗ[R] M_o),
      LinearMap.range ι = LinearMap.ker res →
      ∀ (G_c : Set M_c) (G_o : Set M),
      Submodule.span R G_c = ⊤ → Submodule.span R (res '' G_o) = ⊤ →
      Submodule.span R (ι '' G_c ∪ G_o) = ⊤) ∧
    Function.Injective (fun q : ℕ => (2 : ℕ) ^ q) ∧
    (∀ (F V : Type*) [Field F] [CharZero F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (B : V →ₗ[F] V →ₗ[F] F) (K : Submodule F V),
      (∀ x ∈ K, (∀ y ∈ K, B x y = 0) → x = 0) →
      ∀ (T : Module.End F V) (s : Finset ℕ),
      (Polynomial.aeval T) (∏ q ∈ s, (Polynomial.X - Polynomial.C ((2 : F) ^ q))) = 0 →
      IsCompl K (leftOrthogonal B K) ∧
      DirectSum.IsInternal (fun q : ↥s => T.eigenspace ((2 : F) ^ (q : ℕ)))) ∧
    (∀ (k : Subfield ℂ) (P_HX P_sum : IntermediateField k ℂ) (L R_nc : ℕ)
      (Ω : Fin L → ℂ) (d : Fin R_nc → ℕ) (A : Fin R_nc → Mat2 ℂ),
      (∀ i : Fin R_nc, (A i).det = tPi ^ (d i)) →
      P_sum ≤ IntermediateField.adjoin k (insert tPi (Set.range Ω ∪ matEntries A)) →
      ∀ (dimG_HX dimG_sum : ℕ → ℕ) (dimMT_HX dimMT_sum : ℕ),
      P_HX = P_sum →
      (∀ ℓ, Nat.Prime ℓ → dimG_HX ℓ = dimG_sum ℓ) →
      dimMT_HX = dimMT_sum →
      (∀ ℓ, Nat.Prime ℓ → dimG_sum ℓ = dimMT_sum) →
      dimMT_sum = (1 + L) + (1 + 3 * R_nc) - 1 →
      (dimG_sum 2 : Cardinal) ≤ Algebra.trdeg k P_sum →
      (∀ ℓ, Nat.Prime ℓ → dimG_HX ℓ = dimMT_HX) ∧
      Algebra.trdeg k P_HX = (dimMT_HX : Cardinal) ∧
      dimMT_HX = 1 + L + 3 * R_nc) :=
  ⟨c15_complete_kuga_sato_cohomology_proved.{0, 0}.1,
   fun _ _ _ _ _ _ _ _ _ _ _ ι res hex Gc Go hGc hGo =>
     Deep.thm_6_5_boundary_weight_induction ι res hex Gc Go hGc hGo,
   c15_complete_kuga_sato_cohomology_proved.{0, 0}.2.1,
   fun _ _ _ _ _ _ _ B K hB T s hT =>
     ⟨isCompl_leftOrthogonal_finDim B K hB, leray_pow_two_eigenspace_directSum T s hT⟩,
   c15_p2_assembly⟩

/-- **C16 (Concrete Non-Vacuity Witnesses & Direct Tate-Weight Bridge `D08`).** -/
theorem c16_nonvacuity_concrete_witnesses :
    (∃ g : ModularGroupH ℂ (fun _ : Fin 1 => 11),
      g.1 ∉ SL2Prod ℂ 1 ∧ ((sProj ℂ (fun _ : Fin 1 => 11) g : ℂˣ) : ℂ) = 2) ∧
    (∃ s : ModularGroupH ℂ (fun _ : Fin 1 => 11),
      s.1 ∈ SL2Prod ℂ 1 ∧ s ≠ 1) ∧
    (DWeight (fun _ : Fin 1 => 11) ⟨0, fun _ => 1⟩ = 11 ∧
      DWeight (fun _ : Fin 1 => 11) ⟨-10, fun _ => 1⟩ = 1 ∧
      DWeight (fun _ : Fin 1 => 11) ⟨0, fun _ => 2⟩ = 22) ∧
    (∀ n : ℕ, (piPowRegion n).Nonempty) ∧
    (∃ x : GroupFiberProduct (MonoidHom.id ℚˣ) (sProj ℚ (fun _ : Fin 1 => 11)),
      ((x.1.1 : ℚˣ) : ℚ) = 2) ∧
    Nonempty (AdjointSeparationDataP2 (⊥ : Subfield ℂ)
      (IntermediateField.adjoin (⊥ : Subfield ℂ) {tPi}) 1 Fin.elim0 Fin.elim0) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (r : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ)
      (_pw : ModularPeterWeylDataP2 k env d A),
      (∀ n : ℕ, 1 ≤ n → tPi⁻¹ ^ n ∉ env.P) ∧
      (∀ n : ℕ, 1 ≤ n → (Real.pi : ℂ)⁻¹ ^ n ∉ env.P) ∧
      Transcendental k (Real.pi : ℂ)) :=
  ⟨c16_nonvacuity_concrete_witnesses_proved.1,
   c16_nonvacuity_concrete_witnesses_proved.2.1,
   c16_nonvacuity_concrete_witnesses_proved.2.2.1,
   c16_nonvacuity_concrete_witnesses_proved.2.2.2.1,
   c16_nonvacuity_concrete_witnesses_proved.2.2.2.2.1,
   ⟨adjointSeparationP2WitnessR0⟩,
   fun _ _ _ _ _ pw =>
     ⟨tPi_inv_pow_not_effective pw.toModularPeterWeylData,
      pi_inv_pow_not_effective pw.toModularPeterWeylData,
      pi_transcendental_of_weights pw.toModularPeterWeylData⟩⟩

end NonPeriods

end
