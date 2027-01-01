import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.ConstMulAction

/-!+# Explicit phase slices for the weight-one circle action

A bounded complex functional gives an invariant open chart in a complex normed
space: where its value is nonzero, remove its phase and require its value to be
positive real. The resulting actual homeomorphism is `Circle × positive slice`.

This construction applies to finite-Sobolev spinor spaces without a full gauge
group or a logarithm of a circle-valued map. Smoothness below concerns the actual
scalar and normalization maps; a quotient manifold still needs its own charts
and their compatibility with a regular invariant zero locus.
-/

noncomputable section
namespace IndexTheory.Index.CirclePhaseSlice

open Metric Set Topology

/-- Phase as an actual complex-valued function, smooth away from zero. -/
def phaseScalar (w : ℂ) : ℂ := w / (‖w‖ : ℂ)

theorem norm_phaseScalar {w : ℂ} (hw : w ≠ 0) : ‖phaseScalar w‖ = 1 := by
  simp only [phaseScalar, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr hw)

/-- The actual unit-circle phase, with no choice of an argument branch. -/
def phase (w : {w : ℂ // w ≠ 0}) : Circle :=
  ⟨phaseScalar w, mem_sphere_zero_iff_norm.mpr (norm_phaseScalar w.property)⟩

@[simp] theorem phase_coe (w : {w : ℂ // w ≠ 0}) :
    (phase w : ℂ) = phaseScalar w := rfl

theorem phaseScalar_mul_circle (z : Circle) (w : ℂ) :
    phaseScalar ((z : ℂ) * w) = (z : ℂ) * phaseScalar w := by
  simp only [phaseScalar, norm_mul, Circle.norm_coe, one_mul]
  exact mul_div_assoc _ _ _

theorem phaseScalar_eq_one_of_positive {w : ℂ} (him : w.im = 0) (hre : 0 < w.re) :
    phaseScalar w = 1 := by
  have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using him)
  rw [hw]
  simp only [phaseScalar, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre]
  exact div_self (Complex.ofReal_ne_zero.mpr hre.ne')

@[fun_prop] theorem continuous_phase : Continuous phase := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.div
    (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    (fun w => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.property))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The actual invariant open set where a functional detects the spinor. -/
def chartSet (ℓ : E →L[ℂ] ℂ) : Set E := {v | ℓ v ≠ 0}

/-- Its subtype carries the induced Banach-space topology. -/
abbrev Chart (ℓ : E →L[ℂ] ℂ) := chartSet ℓ

/-- The positive-real phase slice, stated on the actual spinor carrier. -/
def sliceSet (ℓ : E →L[ℂ] ℂ) : Set E :=
  {v | (ℓ v).im = 0 ∧ 0 < (ℓ v).re}

abbrev Slice (ℓ : E →L[ℂ] ℂ) := sliceSet ℓ

theorem isOpen_chartSet (ℓ : E →L[ℂ] ℂ) : IsOpen (chartSet ℓ) :=
  isOpen_ne_fun ℓ.continuous continuous_const

theorem chartSet_circle (ℓ : E →L[ℂ] ℂ) (z : Circle) (v : E) :
    z • v ∈ chartSet ℓ ↔ v ∈ chartSet ℓ := by
  change ℓ ((z : ℂ) • v) ≠ 0 ↔ ℓ v ≠ 0
  rw [map_smul, smul_eq_mul, mul_ne_zero_iff]
  exact and_iff_right (Circle.coe_ne_zero z)

theorem sliceSet_subset_chartSet (ℓ : E →L[ℂ] ℂ) : sliceSet ℓ ⊆ chartSet ℓ := by
  intro v hv hz
  have hr := hv.2
  rw [hz] at hr
  exact lt_irrefl 0 hr

/-- The explicit phase-normalized vector, defined on the ambient space. -/
def normalizeScalar (ℓ : E →L[ℂ] ℂ) (v : E) : E :=
  ((‖ℓ v‖ : ℂ) / ℓ v) • v

theorem functional_normalizeScalar (ℓ : E →L[ℂ] ℂ) {v : E} (hv : ℓ v ≠ 0) :
    ℓ (normalizeScalar ℓ v) = (‖ℓ v‖ : ℂ) := by
  rw [normalizeScalar, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

theorem normalizeScalar_mem_sliceSet (ℓ : E →L[ℂ] ℂ) {v : E} (hv : ℓ v ≠ 0) :
    normalizeScalar ℓ v ∈ sliceSet ℓ := by
  rw [sliceSet, mem_ofPred_eq, functional_normalizeScalar ℓ hv]
  exact ⟨rfl, norm_pos_iff.mpr hv⟩

/-- The actual circle coordinate on a functional chart. -/
def chartPhase (ℓ : E →L[ℂ] ℂ) (v : Chart ℓ) : Circle := phase ⟨ℓ v, v.property⟩

/-- The actual positive-real representative on the functional chart. -/
def normalize (ℓ : E →L[ℂ] ℂ) (v : Chart ℓ) : Slice ℓ :=
  ⟨normalizeScalar ℓ v, normalizeScalar_mem_sliceSet ℓ v.property⟩

theorem phase_smul_normalizeScalar (ℓ : E →L[ℂ] ℂ) {v : E} (hv : ℓ v ≠ 0) :
    phaseScalar (ℓ v) • normalizeScalar ℓ v = v := by
  rw [normalizeScalar, smul_smul, phaseScalar]
  have hn : (‖ℓ v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  rw [div_mul_div_cancel₀ hn, div_self hv, one_smul]

theorem normalizeScalar_circle (ℓ : E →L[ℂ] ℂ) (z : Circle) (v : E) :
    normalizeScalar ℓ (z • v) = normalizeScalar ℓ v := by
  simp only [normalizeScalar, Circle.smul_def, map_smul, smul_eq_mul, norm_mul,
    Circle.norm_coe, one_mul, smul_smul]
  congr 1
  field_simp

theorem normalizeScalar_eq_self (ℓ : E →L[ℂ] ℂ) {v : E} (hv : v ∈ sliceSet ℓ) :
    normalizeScalar ℓ v = v := by
  have hp := phaseScalar_eq_one_of_positive hv.1 hv.2
  have h := phase_smul_normalizeScalar ℓ (sliceSet_subset_chartSet ℓ hv)
  simpa only [hp, one_smul] using h

/-- Restore a spinor from its phase and positive-real slice representative. -/
def restore (ℓ : E →L[ℂ] ℂ) (p : Circle × Slice ℓ) : Chart ℓ :=
  ⟨p.1 • (p.2 : E), (chartSet_circle ℓ p.1 p.2).mpr
    (sliceSet_subset_chartSet ℓ p.2.property)⟩

theorem chartPhase_restore (ℓ : E →L[ℂ] ℂ) (p : Circle × Slice ℓ) :
    chartPhase ℓ (restore ℓ p) = p.1 := by
  apply Circle.ext
  change phaseScalar (ℓ ((p.1 : Circle) • (p.2 : E))) = (p.1 : ℂ)
  rw [Circle.smul_def, map_smul, smul_eq_mul, phaseScalar_mul_circle,
    phaseScalar_eq_one_of_positive p.2.property.1 p.2.property.2, mul_one]

theorem normalize_restore (ℓ : E →L[ℂ] ℂ) (p : Circle × Slice ℓ) :
    normalize ℓ (restore ℓ p) = p.2 := by
  apply Subtype.ext
  exact (normalizeScalar_circle ℓ p.1 p.2).trans
    (normalizeScalar_eq_self ℓ p.2.property)

theorem restore_phase_normalize (ℓ : E →L[ℂ] ℂ) (v : Chart ℓ) :
    restore ℓ (chartPhase ℓ v, normalize ℓ v) = v := by
  apply Subtype.ext
  exact phase_smul_normalizeScalar ℓ v.property

@[fun_prop] theorem continuous_chartPhase (ℓ : E →L[ℂ] ℂ) : Continuous (chartPhase ℓ) :=
  continuous_phase.comp ((ℓ.continuous.comp continuous_subtype_val).subtype_mk
    (fun v => v.property))

@[fun_prop] theorem continuous_normalize (ℓ : E →L[ℂ] ℂ) : Continuous (normalize ℓ) := by
  apply Continuous.subtype_mk
  exact ((Complex.continuous_ofReal.comp (ℓ.continuous.comp continuous_subtype_val).norm).div
    (ℓ.continuous.comp continuous_subtype_val) (fun v => v.property)).smul
      continuous_subtype_val

@[fun_prop] theorem continuous_restore (ℓ : E →L[ℂ] ℂ) : Continuous (restore ℓ) := by
  apply Continuous.subtype_mk
  exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)

/-- Actual local principal-circle coordinates on a complex Banach spinor chart. -/
def phaseHomeomorph (ℓ : E →L[ℂ] ℂ) : Chart ℓ ≃ₜ Circle × Slice ℓ where
  toFun v := (chartPhase ℓ v, normalize ℓ v)
  invFun := restore ℓ
  left_inv := restore_phase_normalize ℓ
  right_inv p := Prod.ext (chartPhase_restore ℓ p) (normalize_restore ℓ p)
  continuous_toFun := (continuous_chartPhase ℓ).prodMk (continuous_normalize ℓ)
  continuous_invFun := continuous_restore ℓ

/-- The actual chart is invariant under scalar Circle. -/
def chartAction (ℓ : E →L[ℂ] ℂ) (z : Circle) (v : Chart ℓ) : Chart ℓ :=
  ⟨z • (v : E), (chartSet_circle ℓ z v).mpr v.property⟩

theorem chartPhase_action (ℓ : E →L[ℂ] ℂ) (z : Circle) (v : Chart ℓ) :
    chartPhase ℓ (chartAction ℓ z v) = z * chartPhase ℓ v := by
  apply Circle.ext
  change phaseScalar (ℓ ((z : ℂ) • (v : E))) = (z : ℂ) * phaseScalar (ℓ v)
  rw [map_smul, smul_eq_mul, phaseScalar_mul_circle]

theorem normalize_action (ℓ : E →L[ℂ] ℂ) (z : Circle) (v : Chart ℓ) :
    normalize ℓ (chartAction ℓ z v) = normalize ℓ v :=
  Subtype.ext (normalizeScalar_circle ℓ z v)

/-- The chart intertwines the actual action with multiplication on the first
factor, while the positive-real slice coordinate is invariant. -/
theorem phaseHomeomorph_action (ℓ : E →L[ℂ] ℂ) (z : Circle) (v : Chart ℓ) :
    phaseHomeomorph ℓ (chartAction ℓ z v) =
      (z * chartPhase ℓ v, normalize ℓ v) :=
  Prod.ext (chartPhase_action ℓ z v) (normalize_action ℓ z v)

/-- A Circle-invariant condition descends exactly to the slice coordinate.
In particular this applies to invariant open neighborhoods and SW zero loci. -/
theorem invariant_mem_iff_slice (ℓ : E →L[ℂ] ℂ) (S : Set E)
    (hS : ∀ (z : Circle) (v : E), z • v ∈ S ↔ v ∈ S) (v : Chart ℓ) :
    (v : E) ∈ S ↔ (normalize ℓ v : E) ∈ S := by
  have h := hS (chartPhase ℓ v) (normalize ℓ v)
  change phaseScalar (ℓ v) • normalizeScalar ℓ v ∈ S ↔ normalizeScalar ℓ v ∈ S at h
  rw [phase_smul_normalizeScalar ℓ v.property] at h
  exact h

/-- Restrict the actual trivialization to any invariant subset, without naming
a future excision manifold or assuming the subset has a smooth structure. -/
def invariantPhaseHomeomorph (ℓ : E →L[ℂ] ℂ) (S : Set E)
    (hS : ∀ (z : Circle) (v : E), z • v ∈ S ↔ v ∈ S) :
    {v : Chart ℓ // (v : E) ∈ S} ≃ₜ
      {p : Circle × Slice ℓ // (p.2 : E) ∈ S} :=
  (phaseHomeomorph ℓ).subtype (invariant_mem_iff_slice ℓ S hS)

/-- A connection factor fixed by Circle is carried through unchanged. -/
def connectionPhaseHomeomorph {K : Type*} [TopologicalSpace K] (ℓ : E →L[ℂ] ℂ) :
    K × Chart ℓ ≃ₜ K × (Circle × Slice ℓ) :=
  (Homeomorph.refl K).prodCongr (phaseHomeomorph ℓ)

/-- Coupled invariant equations and invariant neighborhoods may depend on the
fixed connection factor. Their actual local product coordinates still restrict
without any full gauge quotient or a pre-existing excision manifold. -/
def invariantConnectionPhaseHomeomorph {K : Type*} [TopologicalSpace K]
    (ℓ : E →L[ℂ] ℂ) (S : Set (K × E))
    (hS : ∀ (k : K) (z : Circle) (v : E), (k, z • v) ∈ S ↔ (k, v) ∈ S) :
    {x : K × Chart ℓ // (x.1, (x.2 : E)) ∈ S} ≃ₜ
      {p : K × (Circle × Slice ℓ) // (p.1, (p.2.2 : E)) ∈ S} :=
  (connectionPhaseHomeomorph ℓ).subtype (fun x =>
    invariant_mem_iff_slice ℓ {v | (x.1, v) ∈ S} (hS x.1) x.2)

section PairingChart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pairing after an actual bounded Hilbert inclusion supplies the local
functional. This is the Sobolev-to-L² route; no abstract dual choice is used. -/
def pairingFunctional (ι : E →L[ℂ] H) (v : E) : E →L[ℂ] ℂ :=
  (innerSL ℂ (ι v)).comp ι

/-- A nonzero spinor is already on the positive slice for its own pairing
functional, provided the actual completed inclusion is injective. -/
theorem mem_sliceSet_pairingFunctional (ι : E →L[ℂ] H) (hι : Function.Injective ι)
    {v : E} (hv : v ≠ 0) : v ∈ sliceSet (pairingFunctional ι v) := by
  have hιv : ι v ≠ 0 := by
    intro h
    apply hv
    apply hι
    simpa only [map_zero] using h
  change (inner ℂ (ι v) (ι v)).im = 0 ∧ 0 < (inner ℂ (ι v) (ι v)).re
  rw [inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨trivial, sq_pos_of_pos (norm_pos_iff.mpr hιv)⟩

/-- The explicit pairing charts cover every actual nonzero spinor. -/
theorem mem_chartSet_pairingFunctional (ι : E →L[ℂ] H) (hι : Function.Injective ι)
    {v : E} (hv : v ≠ 0) : v ∈ chartSet (pairingFunctional ι v) :=
  sliceSet_subset_chartSet _ (mem_sliceSet_pairingFunctional ι hι hv)

end PairingChart

section RealSmooth

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The scalar phase is real C-infinity on the actual punctured complex plane. -/
theorem phaseScalar_contDiffAt {n : WithTop ℕ∞} {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ n phaseScalar w := by
  have hn : ContDiffAt ℝ n (fun z : ℂ => (‖z‖ : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_norm ℂ hw)
  exact contDiffAt_id.mul (hn.inv
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)))

/-- The complex scalar coordinate of a functional phase chart is real smooth. -/
theorem chartPhaseScalar_contDiffAt {n : WithTop ℕ∞} (ℓ : E →L[ℂ] ℂ) {v : E} (hv : ℓ v ≠ 0) :
    ContDiffAt ℝ n (fun x => phaseScalar (ℓ x)) v :=
  (phaseScalar_contDiffAt hv).comp v (ℓ.restrictScalars ℝ).contDiff.contDiffAt

/-- The ambient normalization map is real smooth wherever the functional is
nonzero. This is stronger than continuity of a topological quotient chart. -/
theorem normalizeScalar_contDiffAt {n : WithTop ℕ∞} (ℓ : E →L[ℂ] ℂ) {v : E} (hv : ℓ v ≠ 0) :
    ContDiffAt ℝ n (normalizeScalar ℓ) v := by
  have hℓ : ContDiffAt ℝ n (fun x => ℓ x) v :=
    (ℓ.restrictScalars ℝ).contDiff.contDiffAt
  have hn : ContDiffAt ℝ n (fun x => (‖ℓ x‖ : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v (hℓ.norm ℂ hv)
  exact (hn.mul (hℓ.inv hv)).smul contDiffAt_id

theorem normalizeScalar_contDiffOn {n : WithTop ℕ∞} (ℓ : E →L[ℂ] ℂ) :
    ContDiffOn ℝ n (normalizeScalar ℓ) (chartSet ℓ) :=
  fun _ hv => (normalizeScalar_contDiffAt ℓ hv).contDiffWithinAt

/-- The real hyperplane defining the phase slice comes from an actual bounded
real-linear map, rather than an asserted codimension count. -/
def imaginaryFunctional (ℓ : E →L[ℂ] ℂ) : E →L[ℝ] ℝ :=
  Complex.imCLM.comp (ℓ.restrictScalars ℝ)

@[simp] theorem imaginaryFunctional_apply (ℓ : E →L[ℂ] ℂ) (v : E) :
    imaginaryFunctional ℓ v = (ℓ v).im := rfl

theorem isClosed_phaseHyperplane (ℓ : E →L[ℂ] ℂ) :
    IsClosed ((imaginaryFunctional ℓ).ker : Set E) :=
  (imaginaryFunctional ℓ).isClosed_ker

/-- The infinitesimal Circle orbit is transverse to the positive phase slice. -/
theorem imaginaryFunctional_orbit_direction (ℓ : E →L[ℂ] ℂ) (v : E) :
    imaginaryFunctional ℓ (Complex.I • v) = (ℓ v).re := by
  rw [imaginaryFunctional_apply, map_smul, smul_eq_mul, Complex.I_mul_im]

/-- The positive slice is open INSIDE the actual closed real hyperplane. -/
theorem isOpen_positiveSlice_in_hyperplane (ℓ : E →L[ℂ] ℂ) :
    IsOpen {v : (imaginaryFunctional ℓ).ker | 0 < (ℓ (v : E)).re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp
    (ℓ.continuous.comp continuous_subtype_val))

/-- The positive-real slice is exactly an open subset of the actual real
hyperplane, with no substituted model carrier. -/
def sliceHyperplaneHomeomorph (ℓ : E →L[ℂ] ℂ) :
    Slice ℓ ≃ₜ {v : (imaginaryFunctional ℓ).ker // 0 < (ℓ (v : E)).re} where
  toFun v := ⟨⟨v, v.property.1⟩, v.property.2⟩
  invFun v := ⟨v.val, ⟨v.val.property, v.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk
    (fun v : Slice ℓ => v.property.1)).subtype_mk (fun v => v.property.2)
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun v => ⟨v.val.property, v.property⟩)

/-- An explicit real normal vector at any functional-detected spinor. -/
def normalVector (ℓ : E →L[ℂ] ℂ) (v : E) : E := (Complex.I / ℓ v) • v

theorem imaginaryFunctional_normalVector (ℓ : E →L[ℂ] ℂ) {v : E} (hv : ℓ v ≠ 0) :
    imaginaryFunctional ℓ (normalVector ℓ v) = 1 := by
  rw [imaginaryFunctional_apply, normalVector, map_smul, smul_eq_mul,
    div_mul_cancel₀ _ hv, Complex.I_im]

/-- A bounded real-linear right inverse to the phase hyperplane functional. -/
def normalRightInverse (ℓ : E →L[ℂ] ℂ) (v : E) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (normalVector ℓ v)

theorem normalRightInverse_rightInverse (ℓ : E →L[ℂ] ℂ) {v : E} (hv : ℓ v ≠ 0) :
    Function.RightInverse (normalRightInverse ℓ v) (imaginaryFunctional ℓ) := by
  intro r
  change imaginaryFunctional ℓ (r • normalVector ℓ v) = r
  rw [map_smul, imaginaryFunctional_normalVector ℓ hv, smul_eq_mul, mul_one]

/-- Genuine bounded splitting into one real phase direction and the actual
hyperplane. In particular the slice has a one-dimensional real complement. -/
def phaseHyperplaneSplit (ℓ : E →L[ℂ] ℂ) {v : E} (hv : ℓ v ≠ 0) :
    E ≃L[ℝ] ℝ × (imaginaryFunctional ℓ).ker :=
  ContinuousLinearEquiv.equivOfRightInverse (imaginaryFunctional ℓ)
    (normalRightInverse ℓ v) (normalRightInverse_rightInverse ℓ hv)

@[simp] theorem phaseHyperplaneSplit_fst (ℓ : E →L[ℂ] ℂ) {v : E} (hv : ℓ v ≠ 0)
    (x : E) : (phaseHyperplaneSplit ℓ hv x).1 = (ℓ x).im := rfl

/-- The phase condition has a strictly positive derivative in the Circle orbit
direction at every positive-real slice point. -/
theorem orbit_direction_transverse (ℓ : E →L[ℂ] ℂ) (v : Slice ℓ) :
    0 < imaginaryFunctional ℓ (Complex.I • (v : E)) := by
  rw [imaginaryFunctional_orbit_direction]
  exact v.property.2

end RealSmooth

end IndexTheory.Index.CirclePhaseSlice
