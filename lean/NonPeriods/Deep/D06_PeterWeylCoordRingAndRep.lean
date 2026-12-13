-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import NonPeriods.Deep.D05_GeomIntegralityAndGaloisDescent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace NonPeriods.CoordH

open Matrix

variable (K : Type*) [Field K] {r : ℕ} (d : Fin r → ℕ)

/-- The universal block matrix. -/
def block (i : Fin r) : Mat2 (CoordH K d) :=
  !![entry K d i 0, entry K d i 1; entry K d i 2, entry K d i 3]

theorem det_block (i : Fin r) : (block K d i).det = s K d ^ d i := by
  rw [det_fin_two]
  exact det_eq K d i

variable {K d}

section Evaluation

variable {A : Type*} [CommRing A] [Algebra K A]

def coordinates (t : A) (M : Fin r → Mat2 A) : Vars r 4 → A
  | none => t
  | some (i,j) => ![M i 0 0, M i 0 1, M i 1 0, M i 1 1] j

def evalAt (d : Fin r → ℕ) (t : A) (M : Fin r → Mat2 A)
    (ht : IsUnit t) (hM : ∀ i, (M i).det = t ^ d i) : CoordH K d →ₐ[K] A :=
  lift d (coordinates t M) (by exact ht) (by
    intro i
    have h := hM i
    rw [det_fin_two] at h
    exact h)

variable {t : A} {M : Fin r → Mat2 A} {ht : IsUnit t} {hM : ∀ i, (M i).det = t ^ d i}

@[simp] theorem evalAt_s : evalAt d t M ht hM (s K d) = t := by
  unfold evalAt s
  erw [lift_gen]
  rfl

theorem evalAt_block (i : Fin r) (p q : Fin 2) :
    evalAt d t M ht hM (block K d i p q) = M i p q := by
  fin_cases p <;> fin_cases q <;> simp [block, entry, evalAt] <;> erw [lift_gen] <;> rfl

theorem block_ext {f g : CoordH K d →ₐ[K] A} (hs : f (s K d) = g (s K d))
    (hm : ∀ i p q, f (block K d i p q) = g (block K d i p q)) : f = g := by
  apply hom_ext hs
  intro i j
  fin_cases j
  · exact hm i 0 0
  · exact hm i 0 1
  · exact hm i 1 0
  · exact hm i 1 1

end Evaluation

def mat (g : ModularGroupH K d) (i : Fin r) : Mat2 K := (g.val.2 i).val

theorem mat_det (g : ModularGroupH K d) (i : Fin r) :
    (mat g i).det = (g.val.1 : K) ^ d i := by
  have h := congrArg Units.val (g.property i)
  exact h.trans (Units.val_pow_eq_pow_val _ _)

@[simp] theorem mat_one (i : Fin r) : mat (1 : ModularGroupH K d) i = 1 := rfl
@[simp] theorem mat_mul (g h : ModularGroupH K d) (i : Fin r) :
    mat (g * h) i = mat g i * mat h i := rfl

def point (g : ModularGroupH K d) : CoordH K d →ₐ[K] K :=
  evalAt d _ (mat g) g.val.1.isUnit (mat_det g)

@[simp] theorem point_s (g : ModularGroupH K d) :
    point g (s K d) = (g.val.1 : K) := evalAt_s

@[simp] theorem point_block (g : ModularGroupH K d) (i : Fin r) (p q : Fin 2) :
    point g (block K d i p q) = mat g i p q := evalAt_block i p q

/-- Two-sided translation, acting on functions by precomposition. -/
def translate (g h : ModularGroupH K d) : CoordH K d →ₐ[K] CoordH K d :=
  let φ := algebraMap K (CoordH K d)
  evalAt d (φ g.val.1 * s K d * φ h.val.1)
    (fun i => φ.mapMatrix (mat g i) * block K d i * φ.mapMatrix (mat h i))
    (((g.val.1.isUnit.map φ).mul (unit_s K d)).mul (h.val.1.isUnit.map φ)) (by
      intro i
      rw [det_mul, det_mul, ← RingHom.map_det, ← RingHom.map_det, det_block, mat_det,
        mat_det, map_pow, map_pow, mul_pow, mul_pow])

theorem translate_s (g h : ModularGroupH K d) :
    translate g h (s K d) =
      algebraMap K _ g.val.1 * s K d * algebraMap K _ h.val.1 := by
  unfold translate
  exact evalAt_s

theorem translate_block (g h : ModularGroupH K d) (i : Fin r) (p q : Fin 2) :
    translate g h (block K d i p q) =
      ((algebraMap K (CoordH K d)).mapMatrix (mat g i) * block K d i *
        (algebraMap K (CoordH K d)).mapMatrix (mat h i)) p q := by
  unfold translate
  exact evalAt_block i p q

def right (h : ModularGroupH K d) := translate 1 h
def left (g : ModularGroupH K d) := translate g 1

theorem right_s (h : ModularGroupH K d) :
    right h (s K d) = s K d * algebraMap K _ h.val.1 := by
  rw [right, translate_s]
  simp

theorem right_block (h : ModularGroupH K d) (i : Fin r) (p q : Fin 2) :
    right h (block K d i p q) = block K d i p 0 * algebraMap K _ (mat h i 0 q) +
      block K d i p 1 * algebraMap K _ (mat h i 1 q) := by
  rw [right, translate_block, mat_one, map_one, one_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rfl

theorem left_block (g : ModularGroupH K d) (i : Fin r) (p q : Fin 2) :
    left g (block K d i p q) = algebraMap K _ (mat g i p 0) * block K d i 0 q +
      algebraMap K _ (mat g i p 1) * block K d i 1 q := by
  rw [left, translate_block, mat_one, map_one, mul_one, Matrix.mul_apply, Fin.sum_univ_two]
  rfl

@[simp] theorem right_one : right (1 : ModularGroupH K d) = AlgHom.id K _ := by
  apply block_ext
  · simp [right_s]
  intro i p q
  rw [right, translate_block, mat_one, map_one, one_mul, mul_one]
  rfl

theorem right_mul (g h : ModularGroupH K d) : right (g * h) = (right g).comp (right h) := by
  apply block_ext
  · simp [right_s, mul_assoc]
  intro i p q
  simp only [AlgHom.comp_apply, right_block, map_add, map_mul, AlgHom.commutes,
    mat_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The right regular representation by algebra endomorphisms. -/
def rightAction (K : Type*) [Field K] (d : Fin r → ℕ) :
    ModularGroupH K d →* (CoordH K d →ₐ[K] CoordH K d) where
  toFun := right
  map_one' := right_one
  map_mul' := right_mul

theorem point_right (g h : ModularGroupH K d) (x : CoordH K d) :
    point g (right h x) = point (g * h) x := by
  suffices (point g).comp (right h) = point (g * h) from DFunLike.congr_fun this x
  apply block_ext
  · simp [right_s]
  intro i p q
  simp [right_block, Matrix.mul_apply, Fin.sum_univ_two]

/-- A point with prescribed matrices and Tate parameter. -/
def makePoint (d : Fin r → ℕ) (t : Kˣ) (M : Fin r → Mat2 K)
    (hM : ∀ i, (M i).det = (t : K) ^ d i) : ModularGroupH K d :=
  ⟨(t, fun i => GeneralLinearGroup.mkOfDetNeZero (M i)
    (by rw [hM]; exact pow_ne_zero _ t.ne_zero)), fun i => Units.ext
      ((hM i).trans (Units.val_pow_eq_pow_val t _).symm)⟩

def diagPoint (d : Fin r → ℕ) (t : Kˣ) : ModularGroupH K d :=
  makePoint d t (fun i => !![1, 0; 0, (t : K) ^ d i]) (by intro i; simp [det_fin_two])

@[simp] theorem mat_diagPoint (t : Kˣ) (i : Fin r) :
    mat (diagPoint d t) i = !![1, 0; 0, (t : K) ^ d i] := rfl

/-- The cocharacter acting on the second column of block `i` with exponent `d i`. -/
def mu (K : Type*) [Field K] (d : Fin r → ℕ) : Kˣ →* ModularGroupH K d where
  toFun := diagPoint d
  map_one' := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    apply GeneralLinearGroup.ext
    intro p q
    change mat (diagPoint d (1 : Kˣ)) i p q = mat (1 : ModularGroupH K d) i p q
    fin_cases p <;> fin_cases q <;> simp
  map_mul' t u := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    apply GeneralLinearGroup.ext
    intro p q
    change mat (diagPoint d (t*u)) i p q = mat (diagPoint d t * diagPoint d u) i p q
    fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_pow]


/-! A weight is witnessed by a nonzero eigenfunction in the indicated
space. We detect integer characters using the value at the rational unit 2. -/

def Stable (W : Submodule K (CoordH K d)) : Prop :=
  ∀ g : ModularGroupH K d, ∀ f ∈ W, right g f ∈ W

def HasWeight (f : CoordH K d) (b : ℤ) : Prop :=
  ∀ t : Kˣ, right (mu K d t) f = (t.val ^ b) • f

def weights (W : Submodule K (CoordH K d)) : Set ℤ :=
  {b | ∃ f ∈ W, f ≠ 0 ∧ HasWeight f b}

theorem stable_span {ι : Type*} {v : ι → CoordH K d}
    (h : ∀ g : ModularGroupH K d, ∀ i, right g (v i) ∈ Submodule.span K (Set.range v)) :
    Stable (Submodule.span K (Set.range v)) := by
  intro g f hf
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨i, rfl⟩ := hf; exact h g i
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem character_injective [CharZero K] {b c : ℤ}
    (h : ∀ t : Kˣ, t.val ^ b = t.val ^ c) : b = c := by
  have h2 : (2 : K) ^ b = (2 : K) ^ c := h (Units.mk0 2 (by norm_num))
  apply (zpow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)).injective
  apply Rat.cast_injective (α := K)
  simpa using h2

theorem weights_of_basis [CharZero K] {ι : Type*} [Fintype ι]
    {v : ι → CoordH K d} (hv : LinearIndependent K v) (w : ι → ℤ)
    (hw : ∀ i, HasWeight (v i) (w i)) :
    weights (Submodule.span K (Set.range v)) = Set.range w := by
  ext b
  constructor
  · rintro ⟨f, hf, hn, h⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hf
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! he
      exact hn (by rw [← hc]; simp [he])
    refine ⟨i, character_injective (K := K) fun t => ?_⟩
    have ht := h t
    rw [← hc, map_sum, Finset.smul_sum] at ht
    simp only [map_smul, hw _ t, smul_smul] at ht
    have hi' := Fintype.linearIndependent_iffₛ.mp hv
      (fun j => c j * t.val ^ w j) (fun j => t.val ^ b * c j) ht i
    exact mul_left_cancel₀ hi (hi'.trans (mul_comm _ _))
  · rintro ⟨i, rfl⟩
    exact ⟨v i, Submodule.subset_span (Set.mem_range_self _), hv.ne_zero i, hw i⟩

variable (K d)

/-- Integral powers of the unit `s`, including negative Tate twists. -/
def tate (b : ℤ) : CoordH K d := ((unit_s K d).unit ^ b).val

theorem tate_unit (b : ℤ) : IsUnit (tate K d b) := Units.isUnit _

theorem right_tate (g : ModularGroupH K d) (b : ℤ) :
    right g (tate K d b) = ((g.val.1 : K) ^ b) • tate K d b := by
  let ρ := Units.map (right g).toMonoidHom
  let j := Units.map (algebraMap K (CoordH K d)).toMonoidHom
  have hu : ρ (unit_s K d).unit = j g.val.1 * (unit_s K d).unit :=
    Units.ext ((right_s g).trans (mul_comm _ _))
  have h := congrArg Units.val (show ρ ((unit_s K d).unit ^ b) =
      j (g.val.1 ^ b) * (unit_s K d).unit ^ b by rw [map_zpow, hu, mul_zpow, map_zpow])
  rw [Algebra.smul_def, ← Units.val_zpow_eq_zpow_val]
  exact h

theorem tate_weight (b : ℤ) : HasWeight (tate K d b) b :=
  fun t => right_tate K d (mu K d t) b

theorem tate_line [CharZero K] (b : ℤ) :
    Stable (K ∙ tate K d b) ∧ Module.finrank K (K ∙ tate K d b) = 1 ∧
      weights (K ∙ tate K d b) = {b} := by
  let := domain K d
  have hn := (tate_unit K d b).ne_zero
  refine ⟨?_, finrank_span_singleton hn, ?_⟩
  · intro g x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, right_tate, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  · have hli : LinearIndependent K (fun _ : Unit => tate K d b) :=
      .of_subsingleton () hn
    simpa using weights_of_basis hli (fun _ => b) (fun _ => tate_weight K d b)

/-- The four entries, grouped by row and column. -/
def standard (i : Fin r) (p : Fin 2 × Fin 2) : CoordH K d := block K d i p.1 p.2

def standardSpace (i : Fin r) := Submodule.span K (Set.range (standard K d i))

theorem standard_mem (i : Fin r) (p q : Fin 2) :
    block K d i p q ∈ standardSpace K d i :=
  Submodule.subset_span ⟨(p,q), rfl⟩

theorem first_weight (i : Fin r) (p : Fin 2) : HasWeight (block K d i p 0) 0 := by
  intro t
  change right (diagPoint d t) _ = _
  simp [right_block]

theorem second_weight (i : Fin r) (p : Fin 2) :
    HasWeight (block K d i p 1) (d i : ℤ) := by
  intro t
  change right (diagPoint d t) _ = _
  simp [right_block, Algebra.smul_def, mul_comm]

theorem standard_stable (i : Fin r) : Stable (standardSpace K d i) := by
  apply stable_span
  rintro g ⟨p, q⟩
  change right g (block K d i p q) ∈ standardSpace K d i
  rw [right_block, mul_comm, mul_comm (block _ _ _ _ 1), ← Algebra.smul_def, ← Algebra.smul_def]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (standard_mem K d i p 0))
    (Submodule.smul_mem _ _ (standard_mem K d i p 1))

def special (M : Mat2 K) (h : M.det = 1) : ModularGroupH K d :=
  makePoint d 1 (fun _ => M) (by simp [h])

@[simp] theorem mat_special (M : Mat2 K) (h : M.det = 1) (i : Fin r) :
    mat (special K d M h) i = M := rfl

theorem standard_independent (i : Fin r) : LinearIndependent K (standard K d i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have ev (M : Mat2 K) (h : M.det = 1) :
      a (0,0) * M 0 0 + a (0,1) * M 0 1 + (a (1,0) * M 1 0 + a (1,1) * M 1 1) = 0 := by
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, standard] using
      congrArg (point (special K d M h)) ha
  have h₁ := ev !![1,0;0,1] (by simp [det_fin_two])
  have h₂ := ev !![1,1;0,1] (by simp [det_fin_two])
  have h₃ := ev !![1,0;1,1] (by simp [det_fin_two])
  have h₄ := ev !![1,1;1,2] (by simp [det_fin_two]; ring)
  simp only [cons_val_zero, cons_val_one, of_apply] at h₁ h₂ h₃ h₄
  obtain ⟨p,q⟩ := j
  fin_cases p <;> fin_cases q
  · change a (0,0) = 0
    linear_combination h₂ + h₃ - h₄
  · change a (0,1) = 0
    linear_combination h₂ - h₁
  · change a (1,0) = 0
    linear_combination h₃ - h₁
  · change a (1,1) = 0
    linear_combination h₄ + h₁ - h₂ - h₃

theorem standard_dim (i : Fin r) : Module.finrank K (standardSpace K d i) = 4 := by
  exact (finrank_span_eq_card (standard_independent K d i)).trans (by simp)

theorem standard_weights [CharZero K] (i : Fin r) :
    weights (standardSpace K d i) = {0, (d i : ℤ)} := by
  let w : Fin 2 × Fin 2 → ℤ := fun p => if p.2 = 0 then 0 else (d i : ℤ)
  have hw : ∀ p, HasWeight (standard K d i p) (w p) := by
    rintro ⟨p,q⟩
    fin_cases q
    · exact first_weight K d i p
    · exact second_weight K d i p
  rw [standardSpace, weights_of_basis (standard_independent K d i) w hw]
  ext b
  constructor
  · rintro ⟨⟨p,q⟩, rfl⟩
    fin_cases q <;> simp [w]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨(0,0), rfl⟩
    · exact ⟨(0,1), rfl⟩


theorem left_standard (i : Fin r) (g : ModularGroupH K d) (x : CoordH K d)
    (hx : x ∈ standardSpace K d i) : left g x ∈ standardSpace K d i := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨p,q⟩, rfl⟩ := hx
    change left g (block K d i p q) ∈ standardSpace K d i
    rw [left_block, ← Algebra.smul_def, ← Algebra.smul_def]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (standard_mem K d i 0 q))
      (Submodule.smul_mem _ _ (standard_mem K d i 1 q))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- The left and right translates of a single entry generate the four-dimensional
coefficient space. Each of the four entries is itself such a translate. -/
theorem standard_translates (i : Fin r) :
    Submodule.span K (Set.range fun gh : ModularGroupH K d × ModularGroupH K d =>
      left gh.1 (right gh.2 (block K d i 0 0))) = standardSpace K d i := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,h⟩, rfl⟩
    exact left_standard K d i g _ (standard_stable K d i h _ (standard_mem K d i 0 0))
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨p,q⟩, rfl⟩
    apply Submodule.subset_span
    let g := special K d !![0,1;-1,0] (by simp [det_fin_two])
    let h := special K d !![0,-1;1,0] (by simp [det_fin_two])
    fin_cases p <;> fin_cases q
    · exact ⟨(1,1), by simp [standard, left_block]⟩
    · exact ⟨(1,h), by simp [standard, h, right_block, left_block]⟩
    · exact ⟨(g,1), by simp [standard, g, left_block]⟩
    · exact ⟨(g,h), by simp [standard, g, h, right_block, left_block]⟩

/-! The mixed-row products realize the tensor square under right translation.
Symmetric and alternating combinations give the two stable factors. -/

def colProduct (i : Fin r) (j : Fin 2) := block K d i 0 j * block K d i 1 j

def crossTerm (i : Fin r) :=
  block K d i 0 0 * block K d i 1 1 + block K d i 0 1 * block K d i 1 0

def symCoeffs (i : Fin r) : Fin 3 → CoordH K d :=
  ![colProduct K d i 0, crossTerm K d i, colProduct K d i 1]

def symSpace (i : Fin r) := Submodule.span K (Set.range (symCoeffs K d i))

def detLine (i : Fin r) := K ∙ (block K d i).det

def rowTensor (i : Fin r) (p : Fin 2 × Fin 2) :=
  block K d i 0 p.1 * block K d i 1 p.2

def tensorSpace (i : Fin r) := Submodule.span K (Set.range (rowTensor K d i))

theorem right_product (i : Fin r) (g : ModularGroupH K d) (j : Fin 2) :
    right g (colProduct K d i j) =
      (mat g i 0 j ^ 2) • colProduct K d i 0 +
      (mat g i 0 j * mat g i 1 j) • crossTerm K d i +
      (mat g i 1 j ^ 2) • colProduct K d i 1 := by
  simp only [colProduct, crossTerm, map_mul, right_block, Algebra.smul_def, map_pow]
  ring

theorem right_cross (i : Fin r) (g : ModularGroupH K d) :
    right g (crossTerm K d i) =
      (2 * mat g i 0 0 * mat g i 0 1) • colProduct K d i 0 +
      (mat g i 0 0 * mat g i 1 1 + mat g i 1 0 * mat g i 0 1) • crossTerm K d i +
      (2 * mat g i 1 0 * mat g i 1 1) • colProduct K d i 1 := by
  simp only [colProduct, crossTerm, map_mul, map_add, right_block, Algebra.smul_def, map_ofNat]
  ring

theorem sym_stable (i : Fin r) : Stable (symSpace K d i) := by
  have h (a b c : K) :
      a • colProduct K d i 0 + b • crossTerm K d i + c • colProduct K d i 1 ∈ symSpace K d i := by
    have hm (j) : symCoeffs K d i j ∈ symSpace K d i :=
      Submodule.subset_span (Set.mem_range_self j)
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ a (hm 0))
      (Submodule.smul_mem _ b (hm 1))) (Submodule.smul_mem _ c (hm 2))
  apply stable_span
  intro g j
  fin_cases j
  · change right g (colProduct K d i 0) ∈ _
    rw [right_product]
    exact h _ _ _
  · change right g (crossTerm K d i) ∈ _
    rw [right_cross]
    exact h _ _ _
  · change right g (colProduct K d i 1) ∈ _
    rw [right_product]
    exact h _ _ _

theorem right_det (i : Fin r) (g : ModularGroupH K d) :
    right g (block K d i).det = ((mat g i).det) • (block K d i).det := by
  rw [det_block, mat_det, map_pow, right_s, mul_pow, Algebra.smul_def, map_pow, mul_comm]

theorem det_stable (i : Fin r) : Stable (detLine K d i) := by
  intro g x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, right_det, smul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩

theorem det_invariant (i : Fin r) (g : ModularGroupH K d) (h : g.val.1 = 1) :
    right g (block K d i).det = (block K d i).det := by
  simp [right_det, mat_det, h]

theorem det_dim (i : Fin r) : Module.finrank K (detLine K d i) = 1 := by
  let := domain K d
  apply finrank_span_singleton
  rw [det_block]
  exact ((unit_s K d).pow _).ne_zero

/-- The three symmetric coefficients and the determinant are independent.
Evaluate at the identity, a Weyl element, and two unipotent matrices. -/
theorem mixed_unique [CharZero K] (i : Fin r) {a b c e : K}
    (h : a • colProduct K d i 0 + b • crossTerm K d i + c • colProduct K d i 1 +
      e • (block K d i).det = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  have ev (M : Mat2 K) (hm : M.det = 1) :
      a * (M 0 0 * M 1 0) + b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) +
        c * (M 0 1 * M 1 1) + e = 0 := by
    have hv := congrArg (point (special K d M hm)) h
    rw [det_block] at hv
    simpa [colProduct, crossTerm, mul_add, show (special K d M hm).val.1 = 1 from rfl] using hv
  have h₁ := ev !![1,0;0,1] (by simp [det_fin_two])
  have h₂ := ev !![0,1;-1,0] (by simp [det_fin_two])
  have h₃ := ev !![1,0;1,1] (by simp [det_fin_two])
  have h₄ := ev !![1,1;0,1] (by simp [det_fin_two])
  simp only [cons_val_zero, cons_val_one, of_apply] at h₁ h₂ h₃ h₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h₃ - h₁
  · linear_combination h₁ / 2 - h₂ / 2
  · linear_combination h₄ - h₁
  · linear_combination h₁ / 2 + h₂ / 2

theorem sym_independent [CharZero K] (i : Fin r) : LinearIndependent K (symCoeffs K d i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  rw [Fin.sum_univ_three] at ha
  have h := mixed_unique K d i (a := a 0) (b := a 1) (c := a 2) (e := 0)
    (by rw [zero_smul, add_zero]; exact ha)
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

theorem sym_dim [CharZero K] (i : Fin r) : Module.finrank K (symSpace K d i) = 3 :=
  (finrank_span_eq_card (sym_independent K d i)).trans (by simp)

theorem sym_det_disjoint [CharZero K] (i : Fin r) :
    Disjoint (symSpace K d i) (detLine K d i) := by
  rw [Submodule.disjoint_def]
  intro x hx hd
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp hd
  rw [Fin.sum_univ_three] at ha
  have h := mixed_unique K d i (a := a 0) (b := a 1) (c := a 2) (e := -e)
    (by rw [neg_smul, he, add_neg_eq_zero]; exact ha)
  rw [← he, neg_eq_zero.mp h.2.2.2, zero_smul]


theorem tensor_split [CharZero K] (i : Fin r) :
    tensorSpace K d i = symSpace K d i ⊔ detLine K d i ∧
      Disjoint (symSpace K d i) (detLine K d i) := by
  have h (p q : Fin 2) : block K d i 0 p * block K d i 1 q ∈ tensorSpace K d i :=
    Submodule.subset_span ⟨(p,q), rfl⟩
  refine ⟨le_antisymm ?_ (sup_le ?_ ?_), sym_det_disjoint K d i⟩
  · let W := symSpace K d i ⊔ detLine K d i
    have hs (j : Fin 3) : symCoeffs K d i j ∈ W :=
      (show symSpace K d i ≤ W from le_sup_left) (Submodule.subset_span (Set.mem_range_self j))
    have hm : crossTerm K d i ∈ W := hs 1
    have hd : (block K d i).det ∈ W :=
      (show detLine K d i ≤ W from le_sup_right) (Submodule.mem_span_singleton_self _)
    rw [det_fin_two] at hd
    unfold crossTerm at hm
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p,q⟩, rfl⟩
    fin_cases p <;> fin_cases q
    · exact hs 0
    · apply (W.smul_mem_iff (show (2 : K) ≠ 0 by norm_num)).mp
      rw [two_smul K]
      simpa only [add_add_sub_cancel] using! W.add_mem hm hd
    · apply (W.smul_mem_iff (show (2 : K) ≠ 0 by norm_num)).mp
      rw [two_smul K]
      simpa only [add_sub_sub_cancel] using! W.sub_mem hm hd
    · exact hs 2
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact h 0 0
    · exact Submodule.add_mem _ (h 0 1) (h 1 0)
    · exact h 1 1
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = (block K d i).det)
    rw [det_fin_two]
    exact Submodule.sub_mem _ (h 0 1) (h 1 0)

theorem sym_weights [CharZero K] (i : Fin r) :
    weights (symSpace K d i) = {0, (d i : ℤ), 2 * (d i : ℤ)} := by
  let w : Fin 3 → ℤ := ![0, (d i : ℤ), 2 * (d i : ℤ)]
  have hw : ∀ j, HasWeight (symCoeffs K d i j) (w j) := by
    intro j t
    change right (diagPoint d t) _ = _
    fin_cases j
    · change right (diagPoint d t) (colProduct K d i 0) = (t.val ^ (0 : ℤ)) • _
      simp [right_product, symCoeffs]
    · change right (diagPoint d t) (crossTerm K d i) = (t.val ^ (d i : ℤ)) • _
      simp [right_cross, symCoeffs]
    · change right (diagPoint d t) (colProduct K d i 1) = (t.val ^ (2 * (d i : ℤ))) • _
      rw [mul_comm (2 : ℤ), zpow_mul]
      simp [right_product, symCoeffs]
  rw [symSpace, weights_of_basis (sym_independent K d i) w hw]
  ext b
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [w]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem sym_extrema [CharZero K] (i : Fin r) :
    IsLeast (weights (symSpace K d i)) 0 ∧
      IsGreatest (weights (symSpace K d i)) (2 * (d i : ℤ)) := by
  rw [sym_weights]
  refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩⟩ <;>
    rintro x (rfl | rfl | rfl) <;> omega

theorem sym_generated (i : Fin r) {W : Submodule K (CoordH K d)}
    (hs : ∀ g : ModularGroupH K d, g.val.1 = 1 → right g (colProduct K d i 0) ∈ W) :
    symSpace K d i ≤ W := by
  have h0 : colProduct K d i 0 ∈ W := by simpa using hs 1 rfl
  have h1 : colProduct K d i 1 ∈ W := by
    simpa [right_product] using hs (special K d !![0,-1;1,0] (by simp [det_fin_two])) rfl
  have hm : crossTerm K d i ∈ W := by
    have ht : colProduct K d i 0 + crossTerm K d i + colProduct K d i 1 ∈ W := by
      simpa [right_product] using hs (special K d !![1,0;1,1] (by simp [det_fin_two])) rfl
    simpa using W.sub_mem (W.sub_mem ht h1) h0
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  fin_cases j
  · exact h0
  · exact hm
  · exact h1

/-- The whole cyclic module of this one product is exactly the symmetric summand. -/
theorem sym_translates (i : Fin r) :
    Submodule.span K (Set.range fun g : ModularGroupH K d =>
      right g (block K d i 0 0 * block K d i 1 0)) = symSpace K d i := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact sym_stable K d i g _ (Submodule.subset_span ⟨0,rfl⟩)
  · exact sym_generated K d i (fun g _ => Submodule.subset_span ⟨g,rfl⟩)

/-- Even after translation, the alternating component of the product is zero. -/
theorem zero_det_component [CharZero K] (i : Fin r) (g : ModularGroupH K d)
    {u v : CoordH K d} (hu : u ∈ symSpace K d i) (hv : v ∈ detLine K d i)
    (he : right g (block K d i 0 0 * block K d i 1 0) = u + v) : v = 0 := by
  have h : right g (block K d i 0 0 * block K d i 1 0) ∈ symSpace K d i :=
    sym_stable K d i g _ (Submodule.subset_span ⟨0, rfl⟩)
  rw [he] at h
  exact Submodule.disjoint_def.mp (sym_det_disjoint K d i) v
    (by simpa using (symSpace K d i).sub_mem h hu) hv


end NonPeriods.CoordH
