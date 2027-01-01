import IndexTheory.SpinCIndex.Applications.DeterminantAngularOverlap4

/-! Actual manifold derivative of the ORIGINAL determinant bundle-chart change,
and exact pullback compatibility of the local angular covector. No global
angular form, smooth gluing or curvature comparison is asserted. -/

noncomputable section
open Bundle Set Filter Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantAngularChartDerivative4
open IndexTheory.Index.Spin4 DeterminantAngularOverlap4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

def chartTransition (i j : ι) (p : M × ℂ) : M × ℂ :=
  (p.1, (spinCDeterminant (C.transition i j p.1) : ℂ) * p.2)

theorem chartTransition_mfderiv (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (z : ℂ) (X : TangentSpace I x) (v : ℂ) :
    mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (chartTransition C i j) (x,z) (X,v) =
      (X, mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X * z +
        (spinCDeterminant (C.transition i j x) : ℂ) * v) := by
  let δ := fun y => (spinCDeterminant (C.transition i j y) : ℂ)
  have hδ : MDifferentiableAt I 𝓘(ℝ, ℂ) δ x :=
    ((C.contMDiffOn_determinant i j).contMDiffAt
      (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) I Prod.fst (x,z) := mdifferentiableAt_fst
  have hg : MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) Prod.snd (x,z) := mdifferentiableAt_snd
  have hd := hδ.comp (x,z) hf
  have hp := (hf.hasMFDerivAt.prodMk (hd.hasMFDerivAt.mul hg.hasMFDerivAt)).mfderiv
  change mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (chartTransition C i j) (x,z) = _ at hp
  rw [hp, mfderiv_fst, mfderiv_snd]
  have hdf := congrArg (fun L => L (X,v)) (mfderiv_comp (x,z) hδ hf)
  rw [mfderiv_fst] at hdf
  change mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (δ ∘ Prod.fst) (x,z) (X,v) =
    mvfderiv I δ x X at hdf
  change (X, δ x * v + z * (show ℂ from mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
    (δ ∘ Prod.fst) (x,z) (X,v))) =
      (X, mvfderiv I δ x X * z + δ x * v)
  rw [hdf]
  congr 1
  ring

/-- Literal change from the original i bundle chart to the original j chart. -/
def bundleChartTransition (i j : ι) (p : M × ℂ) : M × ℂ :=
  C.determinantCore.localTriv j
    ((C.determinantCore.localTriv i).toOpenPartialHomeomorph.symm p)

theorem bundleChartTransition_eq_chartTransition (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (z : ℂ) :
    bundleChartTransition C i j (x,z) = chartTransition C i j (x,z) := by
  change (x, C.determinantCore.coordChange (C.indexAt x) j x
    (C.determinantCore.coordChange i (C.indexAt x) x z)) =
      (x, C.determinantCore.coordChange i j x z)
  exact congrArg (fun w : ℂ => (x,w))
    (C.determinantCore.coordChange_comp i (C.indexAt x) j x
      ⟨⟨hx.1,C.mem_baseSet_at x⟩,hx.2⟩ z)

/-- The tangent formula is now the actual derivative of the literal bundle-chart change. -/
theorem bundleChartTransition_mfderiv (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (z : ℂ) (X : TangentSpace I x) (v : ℂ) :
    mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ))
      (bundleChartTransition C i j) (x,z) (X,v) =
      (X, mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X * z +
        (spinCDeterminant (C.transition i j x) : ℂ) * v) := by
  have hn : (Prod.fst ⁻¹' (C.baseSet i ∩ C.baseSet j) : Set (M × ℂ)) ∈ 𝓝 (x,z) :=
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).preimage continuous_fst).mem_nhds hx
  have heq : bundleChartTransition C i j =ᶠ[𝓝 (x,z)] chartTransition C i j := by
    filter_upwards [hn] with p hp
    exact bundleChartTransition_eq_chartTransition C i j p.1 hp p.2
  rw [heq.mfderiv_eq]
  exact chartTransition_mfderiv C i j x hx z X v

/-- Exact pullback compatibility under the original determinant bundle-chart derivative. -/
theorem localAngularCovector_bundleChart_pullback (A : SpinCConnectionForms4 C)
    (i j : ι) (x : M) (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    {z : ℂ} (hz : z ≠ 0) (X : TangentSpace I x) (v : ℂ) :
    localAngularCovector A j x ((spinCDeterminant (C.transition i j x) : ℂ) * z)
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ))
        (bundleChartTransition C i j) (x,z) (X,v)) =
      localAngularCovector A i x z (X,v) := by
  rw [bundleChartTransition_mfderiv C i j x hx]
  exact localAngularCovector_overlap A i j x hx hz X v

end IndexTheory.SpinCIndex.DeterminantAngularChartDerivative4
