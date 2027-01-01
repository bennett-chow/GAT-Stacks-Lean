import IndexTheory.SpinCIndex.Applications.DeterminantAngularParametrization4
import IndexTheory.SpinCIndex.Applications.DeterminantConnectionParametrization4
import IndexTheory.SpinCIndex.Applications.ComplexAngularPullback

/-! The normalized intrinsic curvature of the supplied connection is the actual exterior derivative of its angular covector along smooth local parametrizations. This calculation does not identify an integral characteristic class. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantAngularCurvature4
open IndexTheory.Index IndexTheory.Index.Spin4 DeterminantGlobalAngular4
open DeterminantAngularParametrization4 DeterminantConnectionParametrization4
open DeterminantTotalSpaceGeometry4 ComplexAngularPullback
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i,rfl⟩⟩
private instance : ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance : ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)

/-- Actual coordinate pullback of the original global angular covector. -/
def pulledAngular (f : V → C.determinantCore.TotalSpace) (x : V) : V →L[ℝ] ℝ :=
  (angularCovector A (f x)).comp (mfderiv 𝓘(ℝ, V) (I.prod 𝓘(ℝ, ℂ)) f x)

variable [A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞]

/-- Its actual antisymmetric derivative is the normalized intrinsic curvature
of the supplied original determinant connection along the base parametrization. -/
theorem pulledAngular_exterior
    {f : V → C.determinantCore.TotalSpace} {s : Set V} {x : V}
    (hs : IsOpen s) (hf : ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, ℂ)) ∞ f s)
    (hx : x ∈ s) (hz : (f x).snd ≠ 0) (X Y : V) :
    fderiv ℝ (pulledAngular A f) x X Y - fderiv ℝ (pulledAngular A f) x Y X =
      (-1 / (2 * Real.pi)) *
        (show ℂ from riemannOp A.determinantCovariantDerivative (f x).proj
          (mfderiv 𝓘(ℝ, V) I (fun y => (f y).proj) x X)
          (mfderiv 𝓘(ℝ, V) I (fun y => (f y).proj) x Y)
          (show C.determinantCore.Fiber (f x).proj from (1 : ℂ))).im := by
  let i := C.indexAt (f x).proj
  let z : V → ℂ := fun y => (C.determinantCore.localTriv i (f y)).2
  let b : V → M := fun y => (f y).proj
  have hfx := hf.contMDiffAt (hs.mem_nhds hx)
  have hb : ContMDiffAt 𝓘(ℝ, V) I ∞ b x :=
    (projection_contMDiff C (f x)).comp x hfx
  have hbase : b x ∈ C.baseSet i := C.mem_baseSet_at (f x).proj
  have he : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞
      (C.determinantCore.localTriv i) (f x) :=
    (C.determinantCore.localTriv i).contMDiffOn.contMDiffAt
      ((C.determinantCore.localTriv i).open_source.mem_nhds hbase)
  have hzc : ContDiffAt ℝ ∞ z x := (he.snd.comp x hfx).contDiffAt
  have hzne : z x ≠ 0 := by
    intro hz0
    have hn := localTriv_norm_sq C i (f x)
    change ‖z x‖ ^ 2 = ‖(f x).snd‖ ^ 2 at hn
    rw [hz0, norm_zero] at hn
    have hzero : ‖(f x).snd‖ = 0 := by nlinarith [norm_nonneg (f x).snd]
    exact hz (norm_eq_zero.mp hzero)
  have heq : pulledAngular A f =ᶠ[𝓝 x]
      (fun y => (ComplexAngularCovector.angularCovector (z y)).comp (fderiv ℝ z y) +
        ((-1 / (2 * Real.pi)) • Complex.imCLM).comp (chartCoefficient A i b y)) := by
    filter_upwards [hs.mem_nhds hx,
      hb.continuousAt.preimage_mem_nhds ((C.isOpen_baseSet i).mem_nhds hbase),
      hfx.continuousAt.preimage_mem_nhds ((puncturedTotalSpace C).isOpen.mem_nhds hz)]
      with y hy hby hzy
    exact angularCovector_parametrization A i (hf.contMDiffAt (hs.mem_nhds hy)) hby hzy
  rw [heq.fderiv_eq, angularConnection_exterior hzc hzne
    ((chartCoefficient_contDiffAt A i hb hbase).differentiableAt (by simp))]
  rw [chartCoefficient_exterior_eq_riemannOp A hb X Y]

end IndexTheory.SpinCIndex.DeterminantAngularCurvature4
