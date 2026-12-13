-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import NonPeriods.Paper.Statements
import NonPeriods.Proofs.C04_NonPeriodicityPiAndRoots
import NonPeriods.Proofs.C09_FullMonodromyAndGPC
import NonPeriods.Defs.Phase2
import NonPeriods.Deep.D11_RightTranslationAndGoursat
import NonPeriods.Deep.D04_TranscendentalPi
import NonPeriods.Deep.D05_GeomIntegralityAndGaloisDescent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Proofs of the four conditional period theorems. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NonPeriodsRegistry

abbrev Block := Matrix (Fin 2) (Fin 2) ℂ
def t : ℂ := 2 * (Real.pi : ℂ) * Complex.I
def entries {I : Type} (A : I → Block) : Set ℂ :=
  {z | ∃ i p q, z = A i p q}

abbrev Space (n : ℕ) := (Fin n → ℝ) × ℝ

/-- Boolean closure of comparisons between rational polynomials in n+1 variables. -/
def Semialgebraic {n : ℕ} (E : Set (Space n)) : Prop :=
  let R := Algebra.adjoin ℚ (insert (fun x : Space n => x.2)
    (Set.range (fun i : Fin n => fun x : Space n => x.1 i)))
  ∀ C : Set (Space n) → Prop,
    (∀ f ∈ R, ∀ g ∈ R, C {x | f x ≤ g x}) →
    (∀ U V, C U → C V → C (U ∩ V)) → (∀ U, C U → C Uᶜ) → C E

/-- Zero costs no dimensions. Otherwise use the absolute value and Lebesgue volume. -/
def RealFits (x : ℝ) (m : ℕ) : Prop :=
  x = 0 ∨ ∃ n < m, ∃ E : Set (Space n), Semialgebraic E ∧ MeasurableSet E ∧
    volume E = ENNReal.ofReal |x|

def Fits (z : ℂ) (m : ℕ) : Prop := RealFits z.re m ∧ RealFits z.im m
def periods : Set ℂ := {z | ∃ m, Fits z m}

/-- Geometric integrality and preservation of relations for each rational lift. -/
def RationalLift (k : Subfield ℂ) (K : IntermediateField k ℂ) : Prop :=
  ∀ z ∈ IntermediateField.adjoin k periods,
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L)
      (_ : IsDomain (TensorProduct K L (AlgebraicClosure K))) (F : L),
      ∀ p : Polynomial K, Polynomial.aeval z p = 0 ↔ Polynomial.aeval F p = 0

/-- Faithfully flat regular lifts retain divisibility equations. -/
def RegularLift (k : Subfield ℂ) (R : Subalgebra k ℂ) : Prop :=
  ∀ z ∈ periods, ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S)
    (_ : Module.FaithfullyFlat R S) (s : S), ∀ a b : R, (a : ℂ) = (b : ℂ) * z →
      algebraMap R S a = algebraMap R S b * s

abbrev Label (r : ℕ) := ℤ × (Fin r → ℕ)
variable {r : ℕ}

/-- Span of the evaluated pure symmetric power coefficients, with a Tate twist. -/
def component (k : Subfield ℂ) (A : Fin r → Block) (w : Label r) : Submodule k ℂ :=
  Submodule.span k (Set.range fun uv : Fin r → (Fin 2 → k) × (Fin 2 → k) =>
    t ^ w.1 * ∏ i, (∑ p, ∑ q, ((uv i).1 p : ℂ) * A i p q * ((uv i).2 q : ℂ)) ^ w.2 i)

def Expansion (k : Subfield ℂ) (A : Fin r → Block) (z : ℂ) (S : Finset (Label r)) : Prop :=
  ∃ y : Label r → ℂ, (∀ w ∈ S, y w ∈ component k A w ∧ y w ≠ 0) ∧ ∑ w ∈ S, y w = z

def high (d : Fin r → ℕ) (w : Label r) : ℤ := w.1 + ∑ i, (w.2 i : ℤ) * d i

/-- The volume representation has an operator annihilated by a product of
shifts from [0,m). A subquotient exhibits the weights of each occurring block. -/
def Window (d : Fin r → ℕ) (S : Finset (Label r)) (m : ℕ) : Prop :=
  ∃ (M W : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : AddCommGroup W) (_ : Module ℂ W)
    (D : Module.End ℂ M) (E : Module.End ℂ W) (ms : List ℤ),
    (∀ a ∈ ms, 0 ≤ a ∧ a < (m : ℤ)) ∧
    (∀ x, (ms.foldr (fun (a : ℤ) f => (D - (a : ℂ) • LinearMap.id) * f) (1 : Module.End ℂ M)) x = 0) ∧
    ∃ (U : Submodule ℂ M) (h : ∀ x ∈ U, D x ∈ U) (q : U →ₗ[ℂ] W),
      Function.Surjective q ∧ (∀ x : U, q ⟨D x.1, h _ x.2⟩ = E (q x)) ∧
      ∀ w ∈ S, ∀ c : Fin r → ℕ, (∀ i, c i ≤ w.2 i) →
        ∃ v : W, v ≠ 0 ∧ E v = ((w.1 + ∑ i, (c i : ℤ) * d i : ℤ) : ℂ) • v

/-- Polynomial costs form the least filtration containing the prescribed generators. -/
def Cost (k : Subfield ℂ) (d : Fin r → ℕ) (A : Fin r → Block) (z : ℂ) (n : ℕ) : Prop :=
  ∀ B : ℕ → Submodule k ℂ, Monotone B → (1 : ℂ) ∈ B 0 → t ∈ B 1 →
    (∀ i p q, A i p q ∈ B (d i)) →
    (∀ a b x y, x ∈ B a → y ∈ B b → x * y ∈ B (a + b)) → z ∈ B n

def region (n : ℕ) : Set (Space n) :=
  {x | (∀ i, x.1 i ∈ Set.Icc (0 : ℝ) 1) ∧ 0 ≤ x.2 ∧
    x.2 ≤ ∏ i, (4 : ℝ) / (1 + (x.1 i) ^ 2)}

private theorem descend {k : Subfield ℂ} {K : IntermediateField k ℂ} (h : RationalLift k K)
    {z : ℂ} (hz : z ∈ IntermediateField.adjoin k periods) (ha : IsAlgebraic K z) : z ∈ K := by
  obtain ⟨L, hL, hA, hD, F, he⟩ := h z hz
  obtain ⟨p, hp, hz⟩ := ha
  have hf : IsAlgebraic K F := ⟨p, hp, (he p).mp hz⟩
  obtain ⟨c, hc⟩ := NonPeriods.relAlgClosed_of_tensor_algClosure_isDomain K L F hf
  have heq := (he (Polynomial.X - Polynomial.C c)).mpr (by simp [hc])
  have hzc : z = (c : ℂ) := sub_eq_zero.mp (by simpa using heq)
  exact hzc.symm ▸ c.2

private theorem bounds {d : Fin r → ℕ} {S : Finset (Label r)} {m : ℕ}
    (h : Window d S m) (w : Label r) (hw : w ∈ S) :
    0 ≤ w.1 ∧ high d w < (m : ℤ) := by
  obtain ⟨M, W, hM, hMC, hW, hWC, D, E, ms, hm, hd, U, hu, q, hq, hqe, hv⟩ := h
  have hfold (l : List ℤ) : NonPeriods.shiftProd D l =
      l.foldr (fun (a : ℤ) f => (D - (a : ℂ) • LinearMap.id) * f) (1 : Module.End ℂ M) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [NonPeriods.shiftProd_cons, ih, List.foldr_cons]
  have hc (c : Fin r → ℕ) (hle : ∀ i, c i ≤ w.2 i) :
      w.1 + ∑ i, (c i : ℤ) * d i ∈ ms := by
    obtain ⟨v,hv0,he⟩ := hv w hw c hle
    exact NonPeriods.eigenvalue_mem_of_subquotient_annihilated D E ms
      (by rw [hfold]; exact hd) U hu q hq hqe _ v hv0 he
  exact ⟨by simpa using (hm _ (hc (fun _ => 0) (fun _ => Nat.zero_le _))).1,
    (hm _ (hc w.2 (fun _ => le_rfl))).2⟩

private theorem cost_component {k : Subfield ℂ} {A : Fin r → Block} {w : Label r}
    {z : ℂ} (d : Fin r → ℕ) (hz : z ∈ component k A w) (hw : 0 ≤ w.1) :
    Cost k d A z (high d w).toNat := by
  intro B _ h1 ht ha hm
  have hpow {x : ℂ} {a : ℕ} (h : x ∈ B a) (n : ℕ) : x ^ n ∈ B (n * a) := by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hm _ _ _ _ ih h
  have hp {I : Type} (s : Finset I) (f : I → ℂ) (a : I → ℕ) (h : ∀ i, f i ∈ B (a i)) :
      ∏ i ∈ s, f i ∈ B (∑ i ∈ s, a i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hm _ _ _ _ (h i) ih
  apply (show component k A w ≤ B (high d w).toNat from ?_) hz
  apply Submodule.span_le.mpr
  rintro _ ⟨uv, rfl⟩
  have he : (high d w).toNat = w.1.toNat + ∑ i, w.2 i * d i := by
    have hx : high d w = ((w.1.toNat + ∑ i, w.2 i * d i : ℕ) : ℤ) := by
      unfold high
      push_cast
      rw [Int.toNat_of_nonneg hw]
    rw [hx, Int.toNat_natCast]
  rw [he]
  apply hm
  · simpa only [mul_one, ← zpow_natCast, Int.toNat_of_nonneg hw] using hpow ht w.1.toNat
  · apply hp Finset.univ _ (fun i => w.2 i * d i)
    intro i
    apply hpow
    apply (B (d i)).sum_mem
    intro p _
    apply (B (d i)).sum_mem
    intro q _
    rw [mul_comm _ (((uv i).2 q : k) : ℂ)]
    exact (B (d i)).smul_mem ((uv i).2 q) ((B (d i)).smul_mem ((uv i).1 p) (ha i p q))

private theorem cost_expansion {k : Subfield ℂ} {A : Fin r → Block} {z : ℂ}
    {S : Finset (Label r)} (d : Fin r → ℕ) (hx : Expansion k A z S)
    (hb : ∀ w ∈ S, 0 ≤ w.1) (hs : S.Nonempty) : Cost k d A z (S.sup' hs (high d)).toNat := by
  obtain ⟨y,hy,rfl⟩ := hx
  intro B hB h1 ht ha hm
  apply (B _).sum_mem
  intro w hw
  exact hB (Int.toNat_le_toNat (Finset.le_sup' (high d) hw))
    (cost_component d (hy w hw).1 (hb w hw) B hB h1 ht ha hm)

private theorem clear_pow {k : Subfield ℂ} {P : Subalgebra k ℂ} {x z : ℂ}
    (hx : x ∈ P) (hn : x ≠ 0) (h : z ∈ Algebra.adjoin k (insert x⁻¹ (P : Set ℂ))) :
    ∃ n : ℕ, x ^ n * z ∈ P := by
  refine Algebra.adjoin_induction (p := fun u _ => ∃ n : ℕ, x ^ n * u ∈ P) ?_ ?_ ?_ ?_ h
  · rintro u (rfl | hu)
    · exact ⟨1, by simp [hn]⟩
    · exact ⟨0, by simpa using hu⟩
  · intro c
    exact ⟨0, by simp⟩
  · rintro u v _ _ ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b, ?_⟩
    rw [show x ^ (a+b) * (u+v) = x ^ b * (x ^ a * u) + x ^ a * (x ^ b * v) by
      rw [pow_add]; ring]
    exact P.add_mem (P.mul_mem (P.pow_mem hx b) ha) (P.mul_mem (P.pow_mem hx a) hb)
  · rintro u v _ _ ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b, ?_⟩
    rw [show x ^ (a+b) * (u*v) = (x ^ a * u) * (x ^ b * v) by rw [pow_add]; ring]
    exact P.mul_mem ha hb

private theorem flat_division {k : Subfield ℂ} {R : Subalgebra k ℂ}
    (h : RegularLift k R) {z : ℂ} (hz : z ∈ periods)
    (a b : R) (hb : (b : ℂ) ≠ 0) (he : (a : ℂ) = (b : ℂ) * z) : z ∈ R := by
  obtain ⟨S,hS,hA,hF,s,hs⟩ := h z hz
  have hm : algebraMap R S a ∈ (Ideal.span ({b} : Set R)).map (algebraMap R S) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact ⟨s, hs a b he⟩
  have hc := Ideal.mem_comap.mpr hm
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.mem_span_singleton] at hc
  obtain ⟨u,hu⟩ := hc
  have heq : z = (u : ℂ) := mul_left_cancel₀ hb (he.symm.trans (congrArg Subtype.val hu))
  exact heq.symm ▸ u.2

private theorem semi_region (n : ℕ) : Semialgebraic (region n) := by
  let R := Algebra.adjoin ℚ (insert (fun x : Space n => x.2)
    (Set.range (fun i : Fin n => fun x : Space n => x.1 i)))
  intro C le inter _
  have hy : (fun x : Space n => x.2) ∈ R := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hu (i : Fin n) : (fun x : Space n => x.1 i) ∈ R :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have box (s : Finset (Fin n)) :
      C {x : Space n | ∀ i ∈ s, x.1 i ∈ Set.Icc (0 : ℝ) 1} := by
    induction s using Finset.induction_on with
    | empty => simpa using le _ R.zero_mem _ R.zero_mem
    | @insert i s hi ih =>
      have hc := inter _ _ (inter _ _ (le _ R.zero_mem _ (hu i)) (le _ (hu i) _ R.one_mem)) ih
      convert hc using 1
      ext x
      simp [Set.mem_Icc]
  have hbox : C {x : Space n | ∀ i, x.1 i ∈ Set.Icc (0 : ℝ) 1} := by simpa using box .univ
  let den (i : Fin n) := fun x : Space n => 1 + (x.1 i) ^ 2
  have hd : (∏ i, den i) ∈ R := R.prod_mem fun i _ => R.add_mem R.one_mem (R.pow_mem (hu i) 2)
  have h4 : (4 : Space n → ℝ) ∈ R := by
    simp
  have hc := inter _ _ hbox (inter _ _ (le _ R.zero_mem _ hy)
    (le _ (R.mul_mem hy hd) _ (R.pow_mem h4 n)))
  convert hc using 1
  ext x
  have hp : 0 < ∏ i : Fin n, (1 + (x.1 i) ^ 2) := Finset.prod_pos fun i _ => by positivity
  simp [region, den, Finset.prod_div_distrib, le_div_iff₀ hp]

private theorem pi_upper (n : ℕ) :
    Fits ((Real.pi : ℂ) ^ n) (n+1) ∧ IsCompact (region n) ∧ Semialgebraic (region n) ∧
    volume (region n) = ENNReal.ofReal (Real.pi ^ n) := by
  have hc : IsCompact (region n) ∧ volume (region n) = ENNReal.ofReal (Real.pi ^ n) :=
    NonPeriods.c04_non_periodicity_pi_roots_and_volume_proved.2.1 n
  refine ⟨?_, hc.1, semi_region n, hc.2⟩
  rw [← Complex.ofReal_pow]
  refine ⟨Or.inr ⟨n, Nat.lt_succ_self n, region n, semi_region n, hc.1.measurableSet, ?_⟩,
    Or.inl rfl⟩
  rw [Complex.ofReal_re, abs_of_pos (pow_pos Real.pi_pos _)]
  exact hc.2


/-- Theorem 1 and Theorem 4.3 for a finite family (including the empty family).
Assume the volume set is a k-algebra containing the block entries, both orbit lifts
and a weight subquotient for a coefficient expansion of every effective Laurent value. -/
theorem three_tier_classification (k : Subfield ℂ) (d : Fin r → ℕ) (A : Fin r → Block)
    (P : Subalgebra k ℂ) (hp : (P : Set ℂ) = periods)
    (ha : ∀ i p q, A i p q ∈ P)
    (frac : RationalLift k (IntermediateField.adjoin k (insert t (entries A))))
    (reg : RegularLift k (Algebra.adjoin k ({t, t⁻¹} ∪ entries A)))
    (weights : ∀ z ∈ Algebra.adjoin k ({t, t⁻¹} ∪ entries A), ∀ m, Fits z m →
      ∃ S, Expansion k A z S ∧ Window d S m) :
    let K := IntermediateField.adjoin k (insert t (entries A))
    let C := {z : ℂ | IsAlgebraic K z}
    ((IntermediateField.adjoin k periods : Set ℂ) ∩ C = (K : Set ℂ)) ∧
    ((Algebra.adjoin k (insert t⁻¹ periods) : Set ℂ) ∩ C =
      (Algebra.adjoin k ({t, t⁻¹} ∪ entries A) : Set ℂ)) ∧
    (periods ∩ C = (Algebra.adjoin k (insert t (entries A)) : Set ℂ)) := by
  have hpi : (Real.pi : ℂ) ∈ P := by
    change (Real.pi : ℂ) ∈ (P : Set ℂ)
    rw [hp]
    exact ⟨2, by simpa using (pi_upper 1).1⟩
  have hI : Complex.I ∈ P := by
    change Complex.I ∈ (P : Set ℂ)
    rw [hp]
    have h : Fits (1 : ℂ) 1 := by simpa using (pi_upper 0).1
    exact ⟨1, Or.inl Complex.I_re, by simpa using h.1⟩
  have ht : t ∈ P := P.mul_mem (P.mul_mem (by simp) hpi) hI
  let K := IntermediateField.adjoin k (insert t (entries A))
  let R := Algebra.adjoin k ({t, t⁻¹} ∪ entries A)
  let E := Algebra.adjoin k (insert t⁻¹ periods)
  let F := IntermediateField.adjoin k periods
  have gen : insert t (entries A) ⊆ periods := by
    rw [← hp]
    rintro _ (rfl | ⟨i,p,q,rfl⟩)
    · exact ht
    · exact ha i p q
  have hKF : K ≤ F := IntermediateField.adjoin_le_iff.mpr
    (gen.trans (IntermediateField.subset_adjoin k _))
  have hRE : R ≤ E := by
    apply Algebra.adjoin_le
    rintro z ((rfl | rfl) | hz)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (gen (Set.mem_insert _ _)))
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (gen (Set.mem_insert_of_mem _ hz)))
  have hRK : R ≤ K.toSubalgebra := by
    apply Algebra.adjoin_le
    rintro z ((rfl | rfl) | hz)
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
    · exact K.inv_mem (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hz)
  have alg {z : ℂ} (hz : z ∈ K) : IsAlgebraic K z :=
    isAlgebraic_algebraMap (x := (⟨z, hz⟩ : K))
  have regular {z : ℂ} (hz : z ∈ periods) (halg : IsAlgebraic K z) : z ∈ R := by
    have hK := descend frac (IntermediateField.subset_adjoin k periods hz) halg
    obtain ⟨a,b,hb,he⟩ := NonPeriods.exists_modularExtRing_ratio (k := k) (A := A) hK
    exact flat_division reg hz a b hb he
  refine ⟨Set.Subset.antisymm (fun _ h => descend frac h.1 h.2)
    (fun _ h => ⟨hKF h, alg h⟩), Set.Subset.antisymm ?_ (fun _ h => ⟨hRE h, alg (hRK h)⟩),
    Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨he,hc⟩
    have hn : t ≠ 0 := NonPeriods.tPi_ne_zero
    rw [← hp] at he
    obtain ⟨n,hh⟩ := clear_pow ht hn he
    have hmem : t ^ n * z ∈ periods := by rw [← hp]; exact hh
    have hreg := regular hmem
      ((alg (K.pow_mem (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)) n)).mul hc)
    have hi : t⁻¹ ∈ R := Algebra.subset_adjoin (Or.inl (Or.inr rfl))
    change z ∈ R
    simpa only [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul] using
      R.mul_mem (R.pow_mem hi n) hreg
  · rintro z ⟨hz,hc⟩
    by_cases hz0 : z = 0
    · exact hz0.symm ▸ (Algebra.adjoin k _).zero_mem
    obtain ⟨m,hm⟩ := hz
    obtain ⟨S,hx,hw⟩ := weights _ (regular ⟨m,hm⟩ hc) m hm
    have hs : S.Nonempty := by
      by_contra! he
      obtain ⟨y,_,hy⟩ := hx
      exact hz0 (by simpa [he] using hy.symm)
    let B := Algebra.adjoin k (insert t (entries A))
    exact cost_expansion d hx (fun w h => (bounds hw w h).1) hs (fun _ => B.toSubmodule)
      monotone_const B.one_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      (fun i p q => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i,p,q,rfl⟩))
      (fun _ _ _ _ => B.mul_mem)
  · intro z hz
    have hP : Algebra.adjoin k (insert t (entries A)) ≤ P := Algebra.adjoin_le (hp.symm ▸ gen)
    have hK : Algebra.adjoin k (insert t (entries A)) ≤ K.toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin k _)
    exact ⟨by rw [← hp]; exact hP hz, alg (hK hz)⟩


/-- Corollary 4.4. Assume both orbit lifts and weight subquotients
for semialgebraic volume values of finite Laurent sums in π. -/
theorem pi_nonperiods_and_dimensions (k : Subfield ℂ) (hk : ∀ x ∈ k, IsAlgebraic ℚ x)
    (frac : RationalLift k (IntermediateField.adjoin k ({(Real.pi : ℂ)} : Set ℂ)))
    (reg : RegularLift k (Algebra.adjoin k ({(Real.pi : ℂ), (Real.pi : ℂ)⁻¹} : Set ℂ)))
    (tate : ∀ (S : Finset ℤ) (c : ℤ → k), (∀ b ∈ S, c b ≠ 0) → ∀ m,
      Fits (∑ b ∈ S, (c b : ℂ) * (Real.pi : ℂ) ^ b) m →
      Window (r := 0) Fin.elim0 (S.image fun b => (b, Fin.elim0)) m) :
    (Real.pi : ℂ)⁻¹ ∉ periods ∧
    (∀ n : ℕ, 1 ≤ n → (Real.pi : ℂ)⁻¹ ^ n ∉ periods) ∧
    (∀ (u : ℤ) (v : ℕ), 2 ≤ v → ¬ ((v : ℤ) ∣ u) →
      ∀ z : ℂ, z ^ v = (Real.pi : ℂ) ^ u → z ∉ IntermediateField.adjoin k periods) ∧
    (Real.sqrt Real.pi : ℂ) ∉ IntermediateField.adjoin k periods ∧
    (∀ P : Subalgebra k ℂ, (P : Set ℂ) = periods →
      (1 + (Real.pi : ℂ))⁻¹ ∉ Algebra.adjoin k (insert (Real.pi : ℂ)⁻¹ periods)) ∧
    ∀ n : ℕ, IsLeast {m | Fits ((Real.pi : ℂ) ^ n) m} (n + 1) ∧
      IsCompact (region n) ∧ Semialgebraic (region n) ∧
      volume (region n) = ENNReal.ofReal (Real.pi ^ n) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have bound (b : ℤ) (m : ℕ) (h : Fits ((Real.pi : ℂ) ^ b) m) :
      0 ≤ b ∧ b < (m : ℤ) := by
    have hw := tate {b} (fun _ => 1) (by simp) m (by simpa using h)
    have hmem : (b, Fin.elim0) ∈ ({b} : Finset ℤ).image
        (fun b => ((b, Fin.elim0) : Label 0)) := Finset.mem_image.mpr ⟨b, by simp, rfl⟩
    simpa [high] using bounds hw _ hmem
  have hneg (n : ℕ) (hn : 1 ≤ n) : (Real.pi : ℂ)⁻¹ ^ n ∉ periods := by
    rintro ⟨m,hm⟩
    have h := (bound (-(n : ℤ)) m (by simpa [zpow_neg, inv_pow] using hm)).1
    omega
  let K := IntermediateField.adjoin k ({(Real.pi : ℂ)} : Set ℂ)
  have hroot (u : ℤ) (v : ℕ) (hv : 2 ≤ v) (hu : ¬ ((v : ℤ) ∣ u))
      (z : ℂ) (he : z ^ v = (Real.pi : ℂ) ^ u) : z ∉ IntermediateField.adjoin k periods := by
    intro hz
    have ht : Transcendental k (Real.pi : ℂ) :=
      NonPeriods.transcendental_pi_over_algClosure k hk
    apply (NonPeriods.c04_non_periodicity_pi_roots_and_volume_proved.1 k _ ht).2.2 u v hv hu z he
    refine descend frac hz ?_
    have huK : (Real.pi : ℂ) ^ u ∈ K := K.toSubfield.zpow_mem
      (IntermediateField.subset_adjoin k _ (Set.mem_singleton _)) u
    refine ⟨Polynomial.X ^ v - Polynomial.C (⟨_,huK⟩ : K), ?_, ?_⟩
    · intro hzero
      have h := congrArg Polynomial.natDegree hzero
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at h
      omega
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, he]
      exact sub_self _
  refine ⟨by simpa using hneg 1 le_rfl, hneg, hroot, ?_, ?_, ?_⟩
  · apply hroot 1 2 le_rfl (by decide)
    rw [zpow_one, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  · intro P hp hz
    have hpi : (Real.pi : ℂ) ∈ P := by
      change (Real.pi : ℂ) ∈ (P : Set ℂ)
      rw [hp]
      exact ⟨2, by simpa using (pi_upper 1).1⟩
    rw [← hp] at hz
    obtain ⟨n, hn⟩ := clear_pow hpi hπ hz
    let R := Algebra.adjoin k ({(Real.pi : ℂ), (Real.pi : ℂ)⁻¹} : Set ℂ)
    have hx : (Real.pi : ℂ) ∈ R := Algebra.subset_adjoin (Set.mem_insert _ _)
    have hi : (Real.pi : ℂ)⁻¹ ∈ R := Algebra.subset_adjoin (Or.inr rfl)
    have hb : 1 + (Real.pi : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hy : (Real.pi : ℂ) ^ n * (1 + (Real.pi : ℂ))⁻¹ ∈ R := by
      refine flat_division reg (by rw [← hp]; exact hn) ⟨_,R.pow_mem hx n⟩
        ⟨_,R.add_mem R.one_mem hx⟩ hb ?_
      change (Real.pi : ℂ) ^ n = (1 + (Real.pi : ℂ)) * _
      field_simp
    have ht := NonPeriods.transcendental_pi_over_algClosure k hk
    apply (NonPeriods.c04_non_periodicity_pi_roots_and_volume_proved.1 k _ ht).2.1
    change (1 + (Real.pi : ℂ))⁻¹ ∈ R
    simpa only [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hπ, one_pow, one_mul] using
      R.mul_mem (R.pow_mem hi n) hy
  · intro n
    refine ⟨⟨(pi_upper n).1, ?_⟩, (pi_upper n).2⟩
    intro m hm
    have h := (bound n m (by rw [zpow_natCast]; exact hm)).2
    omega


/-- Theorem 2 and Theorem 4.3. For nonzero values with a finite coefficient
expansion, assume the volume-to-weight subquotients and polynomial realization.
The least cost and dimension are both attained. -/
theorem exact_wan_degree (k : Subfield ℂ) (d : Fin r → ℕ) (A : Fin r → Block)
    (lower : ∀ z, z ≠ 0 → ∀ S, Expansion k A z S → ∀ m, Fits z m → Window d S m)
    (upper : ∀ z n, Cost k d A z n → Fits z (n + 1)) :
    (∀ z, z ≠ 0 → ∀ S, Expansion k A z S →
      (z ∈ periods ↔ ∀ w ∈ S, 0 ≤ w.1) ∧
      (z ∈ periods → ∃ hs : S.Nonempty,
        let N := (S.sup' hs (high d)).toNat
        IsLeast {n | Cost k d A z n} N ∧ IsLeast {m | Fits z m} (N + 1))) ∧
    (∀ i p q, A i p q ≠ 0 → IsLeast {m | Fits (A i p q) m} (d i + 1)) := by
  have result (z : ℂ) (hz : z ≠ 0) (S : Finset (Label r)) (hx : Expansion k A z S) :
      (z ∈ periods ↔ ∀ w ∈ S, 0 ≤ w.1) ∧
      (z ∈ periods → ∃ hs : S.Nonempty,
        let N := (S.sup' hs (high d)).toNat
        IsLeast {n | Cost k d A z n} N ∧ IsLeast {m | Fits z m} (N + 1)) := by
    have hs : S.Nonempty := by
      by_contra! he
      obtain ⟨y,_,hy⟩ := hx
      exact hz (by simpa [he] using hy.symm)
    have hf : z ∈ periods → ∀ w ∈ S, 0 ≤ w.1 := by
      rintro ⟨m,hm⟩ w hw
      exact (bounds (lower z hz S hx m hm) w hw).1
    refine ⟨⟨hf, fun hb => ⟨_, upper _ _ (cost_expansion d hx hb hs)⟩⟩, fun h => ?_⟩
    let N := (S.sup' hs (high d)).toNat
    have hcost : Cost k d A z N := cost_expansion d hx (hf h) hs
    have hmin (m : ℕ) (hm : Fits z m) : N + 1 ≤ m := by
      obtain ⟨w, hw, hmax⟩ := Finset.exists_mem_eq_sup' hs (high d)
      have hu := (bounds (lower z hz S hx m hm) w hw).2
      have hb := hf h w hw
      have hsum : (0 : ℤ) ≤ ∑ i, (w.2 i : ℤ) * d i :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      unfold N
      rw [hmax]
      unfold high at *
      omega
    exact ⟨hs, ⟨hcost, fun n hn => Nat.le_of_succ_le_succ (hmin _ (upper z n hn))⟩,
      ⟨upper _ _ hcost, fun m hm => hmin m hm⟩⟩
  refine ⟨result, ?_⟩
  intro i p q hne
  let w : Label r := (0, Pi.single i 1)
  have hx : Expansion k A (A i p q) {w} := by
    refine ⟨fun _ => A i p q, ?_, by simp⟩
    intro v hv
    obtain rfl := Finset.mem_singleton.mp hv
    refine ⟨Submodule.subset_span ?_, hne⟩
    refine ⟨fun _ => (Pi.single p 1, Pi.single q 1), ?_⟩
    simp only [w, zpow_zero, one_mul]
    rw [Finset.prod_eq_single i]
    · simp [Pi.single_apply, apply_ite]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have h := result _ hne _ hx
  obtain ⟨hs, _, hm⟩ := h.2 (h.1.mpr (by simp [w]))
  have he : high d w = (d i : ℤ) := by
    simp [high, w, Pi.single_apply]
  simpa only [Finset.sup'_singleton, he, Int.toNat_natCast] using hm

/-- Trace-zero `2 × 2` matrix Lie algebra `𝔰𝔩₂(K)`. -/
abbrev sl2 (K : Type*) [CommRing K] := LieAlgebra.SpecialLinear.sl (Fin 2) K

/-- Pointwise Lie ring structure on the finite product `Fin r → sl2 K`. -/
instance instLieRingSl2Pi (K : Type*) [CommRing K] (r : ℕ) : LieRing (Fin r → sl2 K) where
  bracket x y i := ⁅x i, y i⁆
  add_lie x y z := funext fun i => add_lie (x i) (y i) (z i)
  lie_add x y z := funext fun i => lie_add (x i) (y i) (z i)
  lie_self x := funext fun i => lie_self (x i)
  leibniz_lie x y z := funext fun i => leibniz_lie (x i) (y i) (z i)

/-- Pointwise `K`-Lie algebra structure on `Fin r → sl2 K`. -/
instance instLieAlgebraSl2Pi (K : Type*) [CommRing K] (r : ℕ) :
    LieAlgebra K (Fin r → sl2 K) where
  lie_smul c x y := funext fun i => lie_smul c (x i) (y i)

abbrev Chart (r : ℕ) := Option (Fin r × Fin 3)
def coords (s : ℂ) (B : Fin r → Block) : Chart r → ℂ
  | none => s
  | some (i, j) => ![B i 0 0, B i 0 1, B i 1 0] j

abbrev Idx (m : ℕ) := Option (Fin m × Fin 2)
variable {m : ℕ}

/-- Tate and rank-two blocks with one copy per occurrence, allowing repetitions. -/
def diagonal (idx : Fin m → Fin r) (A : Fin r → Block) : Matrix (Idx m) (Idx m) ℂ :=
  Matrix.of fun a b => match a, b with
    | none, none => t
    | some (i,p), some (j,q) => if i = j then A (idx i) p q else 0
    | _, _ => 0

def allEntries (P : Matrix (Idx m) (Idx m) ℂ) : Set ℂ := {z | ∃ i j, z = P i j}

private theorem change_bases (k : Subfield ℂ) (P : Matrix (Idx m) (Idx m) ℂ)
    (L R : Matrix (Idx m) (Idx m) k) :
    IntermediateField.adjoin k (allEntries
      (L.map (algebraMap k ℂ) * P * R.map (algebraMap k ℂ))) ≤
      IntermediateField.adjoin k (allEntries P) := by
  let F := IntermediateField.adjoin k (allEntries P)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,j,rfl⟩
  rw [Matrix.mul_apply]
  apply F.sum_mem
  intro a _
  apply F.mul_mem _ (F.algebraMap_mem (R a j))
  rw [Matrix.mul_apply]
  apply F.sum_mem
  intro b _
  exact F.mul_mem (F.algebraMap_mem (L i b))
    (IntermediateField.subset_adjoin k _ ⟨b,a,rfl⟩)

private theorem blocks_field (k : Subfield ℂ) (A : Fin r → Block) (idx : Fin m → Fin r)
    (cover : Function.Surjective idx) :
    IntermediateField.adjoin k (allEntries (diagonal idx A)) =
    IntermediateField.adjoin k (insert t (entries A)) := by
  let F := IntermediateField.adjoin k (insert t (entries A))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,j,rfl⟩
    rcases i with _ | ⟨i,p⟩ <;> rcases j with _ | ⟨j,q⟩
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
    · exact F.zero_mem
    · exact F.zero_mem
    · change (if i = j then A (idx i) p q else 0) ∈ F
      split
      · exact IntermediateField.subset_adjoin k _ (Or.inr ⟨idx i,p,q,rfl⟩)
      · exact F.zero_mem
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (rfl | ⟨i,p,q,rfl⟩)
    · exact IntermediateField.subset_adjoin k _ ⟨none,none,rfl⟩
    · obtain ⟨j,rfl⟩ := cover i
      exact IntermediateField.subset_adjoin k _ ⟨some (j,p),some (j,q),by simp [diagonal]⟩

private def upper (u : ℂ) : Block := !![1,u;0,1]
private def lower (u : ℂ) : Block := !![1,0;u,1]

private theorem three_shears (N : Block) (hn : N.det = 1) (hb : N 0 1 ≠ 0) :
    N = lower ((N 1 1 - 1) / N 0 1) * upper (N 0 1) * lower ((N 0 0 - 1) / N 0 1) := by
  rw [Matrix.det_fin_two] at hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, upper, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  all_goals first | ring1 | linear_combination -hn

private theorem four_shears (M : Block) (hm : M.det = 1) :
    ∃ a b c e : ℂ, M = upper a * lower b * upper c * lower e := by
  let u : ℂ := if M 0 1 = 0 then 1 else 0
  let N := upper u * M
  have hn : N.det = 1 := by
    unfold N
    rw [Matrix.det_mul, hm]
    simp [upper]
  have hb : N 0 1 ≠ 0 := by
    unfold N
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    by_cases h : M 0 1 = 0
    · rw [Matrix.det_fin_two, h, zero_mul, sub_zero] at hm
      have hd := right_ne_zero_of_mul_eq_one hm
      simpa [u, h, upper] using hd
    · simp [u, h, upper]
  have hcancel : upper (-u) * upper u = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨-u, (N 1 1 - 1) / N 0 1, N 0 1, (N 0 0 - 1) / N 0 1, ?_⟩
  calc
    M = upper (-u) * N := by rw [show N = upper u * M from rfl, ← Matrix.mul_assoc,
      hcancel, Matrix.one_mul]
    _ = _ := by
      exact (congrArg (upper (-u) * ·) (three_shears N hn hb)).trans
        (by simp only [Matrix.mul_assoc])

private theorem generated (g : LieSubalgebra ℂ (Fin r → sl2 ℂ)) (hg : g = ⊤)
    (orbit : Set (ℂ × (Fin r → Block)))
    (stable : ∀ x ∈ g, (∀ i, (x i : Block) ^ 2 = 0) →
      ∀ s B, (s, B) ∈ orbit → (s, fun i => (1 + (x i : Block)) * B i) ∈ orbit)
    (s : ℂ) (B : Fin r → Block) (hb : (s,B) ∈ orbit)
    (U : Fin r → Block) (hu : ∀ i, (U i).det = 1) :
    (s, fun i => U i * B i) ∈ orbit := by
  have step (V : ℂ → Block) (tr : ∀ u, (V u - 1).trace = 0)
      (nil : ∀ u, (V u - 1) ^ 2 = 0) (a : Fin r → ℂ) (C : Fin r → Block)
      (h : (s,C) ∈ orbit) : (s, fun i => V (a i) * C i) ∈ orbit := by
    let x (i : Fin r) : sl2 ℂ := ⟨V (a i) - 1, tr _⟩
    have he (i) : 1 + (x i : Block) = V (a i) := add_sub_cancel _ _
    simpa only [he] using stable x (by rw [hg]; trivial) (fun i => nil (a i)) s C h
  have up := step upper (by intro u; norm_num [upper, Matrix.trace_fin_two]) (by
    intro u
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper, sq, Matrix.mul_apply, Fin.sum_univ_two])
  have lo := step lower (by intro u; norm_num [lower, Matrix.trace_fin_two]) (by
    intro u
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower, sq, Matrix.mul_apply, Fin.sum_univ_two])
  choose a b c e he using fun i => four_shears (U i) (hu i)
  simpa only [he, Matrix.mul_assoc] using up a _ (lo b _ (up c _ (lo e B hb)))

/-- Theorem 5.4 for the numerical modular period field. The supplied derived
Lie algebra projects onto each factor without pairwise graphs. The orbit
projects onto the punctured Tate line and is stable under exponentials of
square-zero elements of this Lie algebra. Assume polynomial propagation along
the orbit and a k-basis comparison with the indicated repeated blocks. -/
theorem modular_period_field (k : Subfield ℂ) (d : Fin r → ℕ) (A : Fin r → Block)
    (det : ∀ i, (A i).det = t ^ d i)
    (idx : Fin m → Fin r) (cover : Function.Surjective idx)
    (P : Matrix (Idx m) (Idx m) ℂ) (L R : (Matrix (Idx m) (Idx m) k)ˣ)
    (compare : P = L.val.map (algebraMap k ℂ) * diagonal idx A * R.val.map (algebraMap k ℂ))
    (g : LieSubalgebra ℂ (Fin r → sl2 ℂ))
    (proj : ∀ i, Function.Surjective (fun x : g => x.1 i))
    (separate : ∀ i j : Fin r, i ≠ j → ∀ θ : sl2 ℂ ≃ₗ⁅ℂ⁆ sl2 ℂ,
      ∃ x ∈ g, x j ≠ θ (x i))
    (orbit : Set (ℂ × (Fin r → Block)))
    (tate : ∀ s : ℂ, s ≠ 0 → ∃ B, (s, B) ∈ orbit ∧ ∀ i, (B i).det = s ^ d i)
    (stable : ∀ x ∈ g, (∀ i, (x i : Block) ^ 2 = 0) →
      ∀ s B, (s, B) ∈ orbit → (s, fun i => (1 + (x i : Block)) * B i) ∈ orbit)
    (propagate : ∀ p : MvPolynomial (Chart r) k, MvPolynomial.aeval (coords t A) p = 0 →
      ∀ s B, (s, B) ∈ orbit → MvPolynomial.aeval (coords s B) p = 0) :
    g = ⊤ ∧ AlgebraicIndependent k (coords t A) ∧
    IntermediateField.adjoin k (allEntries P) = IntermediateField.adjoin k (insert t (entries A)) ∧
    Algebra.trdeg k (IntermediateField.adjoin k (allEntries P)) = (1 + 3 * r : Cardinal) ∧
    Algebra.trdeg k (IntermediateField.adjoin k (insert t (entries A))) = (1 + 3 * r : Cardinal) := by
  have hg : g = ⊤ := by
    rcases NonPeriods.ribet_goursat_sl2_dichotomy g proj with h | ⟨i, j, hij, θ, h⟩
    · exact h
    · obtain ⟨x, hx, hn⟩ := separate i j hij θ
      exact (hn (h x hx)).elim
  have hi : AlgebraicIndependent k (coords t A) := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    apply MvPolynomial.funext_set (fun _ => ({0} : Set k)ᶜ)
      (fun _ => (Set.finite_singleton _).infinite_compl)
    intro x hx
    let y : Chart r → ℂ := fun j => algebraMap k ℂ (x j)
    have hy (j : Chart r) : y j ≠ 0 :=
      (map_ne_zero (algebraMap k ℂ)).mpr (show x j ≠ 0 from hx j (Set.mem_univ _))
    let s := y none
    let M : Fin r → Block := fun i =>
      !![y (some (i, 0)), y (some (i, 1));
         y (some (i, 2)), (s ^ d i + y (some (i, 1)) * y (some (i, 2))) / y (some (i, 0))]
    have hm (i) : (M i).det = s ^ d i := by
      rw [Matrix.det_fin_two]
      change y (some (i, 0)) * ((s ^ d i + y (some (i, 1)) * y (some (i, 2))) /
        y (some (i, 0))) - y (some (i, 1)) * y (some (i, 2)) = _
      rw [mul_div_cancel₀ _ (hy _), add_sub_cancel_right]
    obtain ⟨B, hb, hd⟩ := tate s (hy none)
    have hn (i) : (B i).det ≠ 0 := by rw [hd i]; exact pow_ne_zero _ (hy none)
    let U (i : Fin r) := M i * (B i)⁻¹
    have hu (i) : (U i).det = 1 := by
      unfold U
      rw [Matrix.det_mul, hm, ← hd i, mul_comm]
      exact Matrix.det_nonsing_inv_mul_det _ (isUnit_iff_ne_zero.mpr (hn i))
    have hprod : (fun i => U i * B i) = M := by
      funext i
      exact (Matrix.mul_assoc _ _ _).trans
        (by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn i)), Matrix.mul_one])
    have ho := generated g hg orbit stable s B hb U hu
    rw [hprod] at ho
    have hc : coords s M = y := by
      funext j
      rcases j with _ | ⟨i,j⟩
      · rfl
      · fin_cases j <;> rfl
    have he := propagate p hp s M ho
    rw [hc, MvPolynomial.aeval_def] at he
    rw [map_zero]
    apply (algebraMap k ℂ).injective
    rw [map_zero]
    rw [MvPolynomial.eval₂_comp]
    exact he
  have hiL : L.inv.map (algebraMap k ℂ) * L.val.map (algebraMap k ℂ) = 1 := by
    rw [← Matrix.map_mul, L.inv_val, Matrix.map_one _ (map_zero _) (map_one _)]
  have hiR : R.val.map (algebraMap k ℂ) * R.inv.map (algebraMap k ℂ) = 1 := by
    rw [← Matrix.map_mul, R.val_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hinv : L.inv.map (algebraMap k ℂ) * P * R.inv.map (algebraMap k ℂ) = diagonal idx A := by
    rw [compare, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hiL, Matrix.one_mul,
      Matrix.mul_assoc, hiR, Matrix.mul_one]
  have hf : IntermediateField.adjoin k (allEntries P) =
      IntermediateField.adjoin k (insert t (entries A)) := by
    rw [← blocks_field k A idx cover]
    apply le_antisymm
    · rw [compare]
      exact change_bases k _ _ _
    · have h := change_bases k P L.inv R.inv
      rwa [hinv] at h
  have hle : IntermediateField.adjoin k (Set.range (coords t A)) ≤
      IntermediateField.adjoin k (insert t (entries A)) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    apply IntermediateField.subset_adjoin
    rcases j with _ | ⟨i,j⟩
    · exact Set.mem_insert _ _
    · right
      fin_cases j
      · exact ⟨i, 0, 0, rfl⟩
      · exact ⟨i, 0, 1, rfl⟩
      · exact ⟨i, 1, 0, rfl⟩
  have htr : Algebra.trdeg k (IntermediateField.adjoin k (insert t (entries A))) =
      (1 + 3 * r : Cardinal) := by
    refine le_antisymm (NonPeriods.ModularGenerators.trdeg_modular_le k d A det) ?_
    have hl := trdeg_le_of_injective (IntermediateField.inclusion hle)
      (IntermediateField.inclusion hle).injective
    rw [(NonPeriods.ModularGenerators.independent_iff _).mp hi] at hl
    simpa [Chart, Cardinal.mk_fintype, add_comm, mul_comm] using hl
  exact ⟨hg, hi, hf, hf.symm ▸ htr, htr⟩

end NonPeriodsRegistry
end
end
