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

/-!
# Non-periods

Four conditional results about period intersections, powers of π, minimum volume
dimension and modular transcendence. The hypotheses describe the needed orbit,
weight and realization data. Identifying these with the geometric objects in
the paper remains external. Here the effective set is defined by volumes.
The four open statements have proofs in RegistrySolution.
-/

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end NonPeriodsRegistry
end
end
