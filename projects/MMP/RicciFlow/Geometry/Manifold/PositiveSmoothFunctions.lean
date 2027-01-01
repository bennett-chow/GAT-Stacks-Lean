/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapSuperposition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Positive smooth scalar functions

This is the ordinary positive subtype of bundled smooth functions. Exponential
and logarithm are inverse homeomorphisms for the installed smooth topology,
including on noncompact manifolds without a uniform positivity margin.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

/-- The inherited subtype of everywhere strictly positive smooth scalar functions. -/
abbrev PositiveSmoothFunctions (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  SmoothMapTopology.RangeIn E M (Ioi 0)

namespace PositiveSmoothFunctions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The literal exponential of a bundled smooth real function. -/
def exp (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : PositiveSmoothFunctions E M :=
  ⟨⟨fun x => Real.exp (u x), Real.contDiff_exp.contMDiff.comp u.contMDiff⟩,
    fun x => Real.exp_pos (u x)⟩

/-- Exponential has its real pointwise value. -/
@[simp] theorem exp_apply (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    (exp u).val x = Real.exp (u x) := rfl

private theorem log_smooth : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
  Real.contDiffOn_log.mono (fun _ hx => ne_of_gt hx)

/-- The literal logarithm on the positive subtype. -/
def log (u : PositiveSmoothFunctions E M) : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  SmoothMapTopology.superposition Real.log log_smooth u

/-- Logarithm has its real pointwise value. -/
@[simp] theorem log_apply (u : PositiveSmoothFunctions E M) (x : M) :
    log u x = Real.log (u.val x) := rfl

/-- Logarithm is the left inverse of exponential on actual smooth functions. -/
@[simp] theorem log_exp (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : log (exp u) = u := by
  ext x
  exact Real.log_exp (u x)

/-- Exponential is the right inverse of logarithm on the actual positive subtype. -/
@[simp] theorem exp_log (u : PositiveSmoothFunctions E M) : exp (log u) = u := by
  apply Subtype.ext
  ext x
  exact Real.exp_log (u.property x)

private theorem inv_smooth : ContDiffOn ℝ ∞ (fun x : ℝ => x⁻¹) (Ioi 0) :=
  contDiffOn_id.inv (fun _ hx => ne_of_gt hx)

/-- Positive reciprocal, with the same inherited positive-function carrier. -/
def inv (u : PositiveSmoothFunctions E M) : PositiveSmoothFunctions E M :=
  ⟨SmoothMapTopology.superposition (fun x : ℝ => x⁻¹) inv_smooth u,
    fun x => (show 0 < (u.val x)⁻¹ from inv_pos.mpr (u.property x))⟩

/-- Positive reciprocal has its actual pointwise value. -/
@[simp] theorem inv_apply (u : PositiveSmoothFunctions E M) (x : M) :
    (inv u).val x = (u.val x)⁻¹ := rfl

/-- A positive smooth function times its constructed reciprocal is one. -/
@[simp] theorem mul_inv (u : PositiveSmoothFunctions E M) : u.val * (inv u).val = 1 := by
  ext x
  exact mul_inv_cancel₀ (show u.val x ≠ 0 from ne_of_gt (u.property x))

/-- The reciprocal times the original positive smooth function is one. -/
@[simp] theorem inv_mul (u : PositiveSmoothFunctions E M) : (inv u).val * u.val = 1 := by
  rw [mul_comm, mul_inv]

/-- Positive reciprocal is involutive on the actual subtype. -/
@[simp] theorem inv_inv (u : PositiveSmoothFunctions E M) : inv (inv u) = u := by
  apply Subtype.ext
  ext x
  exact _root_.inv_inv (u.val x)

private theorem sqrt_smooth : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) :=
  contDiffOn_id.sqrt (fun _ hx => ne_of_gt hx)

/-- The positive square root, with its genuine smoothness on the positive domain. -/
def sqrt (u : PositiveSmoothFunctions E M) : PositiveSmoothFunctions E M :=
  ⟨SmoothMapTopology.superposition Real.sqrt sqrt_smooth u,
    fun x => Real.sqrt_pos.mpr (u.property x)⟩

/-- The constructed positive square root has its actual real pointwise value. -/
@[simp] theorem sqrt_apply (u : PositiveSmoothFunctions E M) (x : M) :
    (sqrt u).val x = Real.sqrt (u.val x) := rfl

/-- Squaring the positive smooth square root recovers the original smooth function. -/
@[simp] theorem sqrt_sq (u : PositiveSmoothFunctions E M) : (sqrt u).val ^ 2 = u.val := by
  ext x
  exact Real.sq_sqrt (le_of_lt (u.property x))

variable [FiniteDimensional ℝ E]

/-- Exponential is continuous in every compact chart derivative. -/
theorem continuous_exp : Continuous (exp (E := E) (M := M)) := by
  apply Continuous.subtype_mk
  exact SmoothMapTopology.continuous_postcomp
    ⟨Real.exp, Real.contDiff_exp.contMDiff⟩

/-- Logarithm is continuous on the positive subtype, without a global positive margin. -/
theorem continuous_log : Continuous (log (E := E) (M := M)) :=
  SmoothMapTopology.continuous_superposition isOpen_Ioi Real.log log_smooth

/-- Exponential and actual logarithm identify smooth functions with the positive subtype. -/
def expHomeomorph : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ ≃ₜ PositiveSmoothFunctions E M where
  toFun := exp
  invFun := log
  left_inv := log_exp
  right_inv := exp_log
  continuous_toFun := continuous_exp
  continuous_invFun := continuous_log

/-- The homeomorphism is actual exponential. -/
@[simp] theorem expHomeomorph_apply (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    expHomeomorph u = exp u := rfl

/-- The inverse homeomorphism is actual logarithm. -/
@[simp] theorem expHomeomorph_symm_apply (u : PositiveSmoothFunctions E M) :
    expHomeomorph.symm u = log u := rfl

/-- Positive reciprocal is continuous in the inherited smooth topology. -/
theorem continuous_inv : Continuous (inv (E := E) (M := M)) := by
  apply Continuous.subtype_mk
  exact SmoothMapTopology.continuous_superposition isOpen_Ioi _ inv_smooth

/-- Positive square root is continuous in the inherited smooth topology. -/
theorem continuous_sqrt : Continuous (sqrt (E := E) (M := M)) := by
  apply Continuous.subtype_mk
  exact SmoothMapTopology.continuous_superposition isOpen_Ioi Real.sqrt sqrt_smooth

/-- Arbitrary parameter continuity is equivalent before and after exponential. -/
theorem continuous_exp_iff {P : Type*} [TopologicalSpace P]
    (u : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    Continuous (fun p => exp (u p)) ↔ Continuous u :=
  expHomeomorph.comp_continuous_iff

/-- Arbitrary parameter continuity is equivalent before and after logarithm. -/
theorem continuous_log_iff {P : Type*} [TopologicalSpace P]
    (u : P → PositiveSmoothFunctions E M) :
    Continuous (fun p => log (u p)) ↔ Continuous u :=
  expHomeomorph.symm.comp_continuous_iff

/-- Exponential preserves and reflects convergence along every filter. -/
theorem tendsto_exp_iff {P : Type*} {l : Filter P}
    (u : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    Tendsto (fun p => exp (u p)) l (𝓝 (exp v)) ↔ Tendsto u l (𝓝 v) := by
  constructor
  · intro h
    have h' := (continuous_log.tendsto (exp v)).comp h
    change Tendsto (fun p => log (exp (u p))) l (𝓝 (log (exp v))) at h'
    simpa only [log_exp] using h'
  · exact (continuous_exp.tendsto v).comp

/-- Logarithm preserves and reflects convergence along every filter. -/
theorem tendsto_log_iff {P : Type*} {l : Filter P}
    (u : P → PositiveSmoothFunctions E M) (v : PositiveSmoothFunctions E M) :
    Tendsto (fun p => log (u p)) l (𝓝 (log v)) ↔ Tendsto u l (𝓝 v) := by
  constructor
  · intro h
    have h' := (continuous_exp.tendsto (log v)).comp h
    change Tendsto (fun p => exp (log (u p))) l (𝓝 (exp (log v))) at h'
    simpa only [exp_log] using h'
  · exact (continuous_log.tendsto v).comp

/-- Positive reciprocal preserves arbitrary continuously parametrized families. -/
theorem continuous_inv_of_continuous {P : Type*} [TopologicalSpace P]
    {u : P → PositiveSmoothFunctions E M} (hu : Continuous u) :
    Continuous (fun p => inv (u p)) := continuous_inv.comp hu

/-- Positive square root preserves arbitrary continuously parametrized families. -/
theorem continuous_sqrt_of_continuous {P : Type*} [TopologicalSpace P]
    {u : P → PositiveSmoothFunctions E M} (hu : Continuous u) :
    Continuous (fun p => sqrt (u p)) := continuous_sqrt.comp hu

end PositiveSmoothFunctions
