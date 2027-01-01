import IndexTheory.SpinCIndex.Applications.DeterminantAngularSmooth4

/-! Actual angular-covector pullback along an arbitrary smooth manifold domain. This extends the vector-space parametrization formula to full open bundle charts, preserving original derivatives and connection coefficients. -/

noncomputable section
open Bundle Set Filter Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantAngularManifoldPullback4
open IndexTheory.Index.Spin4 DeterminantGlobalAngular4 DeterminantAngularSmooth4
open DeterminantTotalSpaceGeometry4 CotangentPullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ V G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

/-- Actual pullback along a smooth parametrization of the original total space. -/
theorem angularCovector_manifold_pullback (i : ι)
    {f : N → C.determinantCore.TotalSpace} {x : N}
    (hf : ContMDiffAt K (I.prod 𝓘(ℝ, ℂ)) ∞ f x)
    (hx : (f x).proj ∈ C.baseSet i) (hz : (f x).snd ≠ 0) :
    (angularCovector A (f x)).comp (mfderiv K (I.prod 𝓘(ℝ, ℂ)) f x) =
      (ComplexAngularCovector.angularCovector (C.determinantCore.localTriv i (f x)).2).comp
        (mvfderiv K (fun y => (C.determinantCore.localTriv i (f y)).2) x) +
      (show TangentSpace K x →L[ℝ] ℝ from ((-1 / (2 * Real.pi)) • Complex.imCLM).comp
        ((A.determinantForm i (f x).proj).comp
          (mfderiv K I (fun y => (f y).proj) x))) := by
  let e := C.determinantCore.localTriv i
  have he : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞ e (f x) :=
    e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx)
  have hproj := mfderiv_comp x ((projection_contMDiff C (f x)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  have hcoord := mfderiv_comp x (he.snd.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [angularCovector_eq_chart A i (f x) hx hz, chartAngularCovector_eq_logarithmic A i (f x) hx]
  ext X
  have hp := congrArg (fun L => L X) hproj
  have hc := congrArg (fun L => L X) hcoord
  change mvfderiv K (fun y => (e (f y)).2) x X =
    mvfderiv (I.prod 𝓘(ℝ, ℂ)) (fun p => (e p).2) (f x)
      (mfderiv K (I.prod 𝓘(ℝ, ℂ)) f x X) at hc
  change mfderiv K I (fun y => (f y).proj) x X =
    mfderiv (I.prod 𝓘(ℝ, ℂ)) I (fun p : C.determinantCore.TotalSpace => p.proj) (f x)
      (mfderiv K (I.prod 𝓘(ℝ, ℂ)) f x X) at hp
  change (-1 / (2 * Real.pi)) * (((e (f x)).2)⁻¹ *
      mvfderiv (I.prod 𝓘(ℝ, ℂ)) (fun p => (e p).2) (f x)
        (mfderiv K (I.prod 𝓘(ℝ, ℂ)) f x X) +
      A.determinantForm i (f x).proj
        (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (fun p : C.determinantCore.TotalSpace => p.proj)
          (f x) (mfderiv K (I.prod 𝓘(ℝ, ℂ)) f x X))).im = _
  rw [← hp, ← hc, Complex.add_im, mul_add]
  rfl

end IndexTheory.SpinCIndex.DeterminantAngularManifoldPullback4
