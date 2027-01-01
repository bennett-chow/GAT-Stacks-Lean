import IndexTheory.Integration.TopFormChangeVariables
import IndexTheory.Integration.TopFormOpenRestriction
import DifferentialGeometry.Topology.Manifold.Sigma
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphRange
import DifferentialGeometry.Topology.Manifold.OpenTarget

/-! # Top-form integration on a finite disjoint union -/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry Filter
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

variable {ι E H : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace H] [Nonempty H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (X i)] [∀ i, CompactSpace (X i)]
  {n : ℕ}

private local instance : MeasurableSpace (Σ i, X i) := borel (Σ i, X i)
private local instance : BorelSpace (Σ i, X i) := ⟨rfl⟩

-- The chart calculation follows the pinned SigmaOrientation proof; keeping it
-- private avoids that module's unrelated three-manifold orientation imports.
omit [Fintype ι] [FiniteDimensional ℝ E] [Nontrivial E] [I.Boundaryless]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (X i)] [∀ i, CompactSpace (X i)] in
private theorem sigmaInclusion_derivative (i : ι) (x : X i) :
    mfderiv I I (Sigma.mk i : X i → Σ j, X j) x = ContinuousLinearMap.id ℝ E := by
  have hchart : writtenInExtChartAt I I x (Sigma.mk i : X i → Σ j, X j) =ᶠ[𝓝[range I] (extChartAt I x x)] id := by
    have hmem : I.symm ⁻¹' (chartAt H x).target ∩ range I ∈
        𝓝[range I] (extChartAt I x x) := by
      rw [← I.image_eq (chartAt H x).target]
      exact (chartAt H x).extend_image_target_mem_nhds (mem_chart_source H x)
    filter_upwards [hmem] with y hy
    rcases hy with ⟨hyT, ⟨z,rfl⟩⟩
    simp [writtenInExtChartAt,extChartAt,Topology.sigmaChartedSpace_chartAt,
      sigma_mk_injective.extend_apply (chartAt H x),
      (chartAt H x).right_inv (by simpa [Set.mem_preimage,I.left_inv] using hyT)]
  have hd : HasMFDerivAt I I (Sigma.mk i : X i → Σ j, X j) x
      (ContinuousLinearMap.id ℝ E) := by
    refine ⟨continuous_sigmaMk.continuousAt,?_⟩
    exact (hasFDerivWithinAt_id _ (range I)).congr_of_eventuallyEq hchart
      (by simp [writtenInExtChartAt,extChartAt,Topology.sigmaChartedSpace_chartAt,
        sigma_mk_injective.extend_apply (chartAt H x)])
  exact hd.mfderiv

/-- A smooth top form on a finite disjoint union integrates as the sum of its
pullbacks by the actual component inclusions. The auxiliary metrics on the
union and on its components can be chosen independently. This includes the
empty disjoint union. -/
theorem integralTopForm_sigma
    (g : SmoothRiemannianMetric I (Σ i, X i))
    (q : ∀ i, SmoothRiemannianMetric I (X i))
    (hdim : Module.finrank ℝ E = n)
    (o : ∀ i, ManifoldOrientation I (X i) n)
    (α : DifferentialForm I (Σ i, X i) n) :
    integralTopForm g (Topology.manifoldOrientationUnion hdim o) α =
      ∑ i, integralTopForm (q i) (o i)
        (DifferentialForm.pullback (Sigma.mk i)
          (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) i).contMDiff α) := by
  classical
  let oS := Topology.manifoldOrientationUnion hdim o
  let s : ι → Set (Σ i, X i) := fun i => range (Sigma.mk i)
  have hcover : (⋃ i, s i) = univ := by
    apply eq_univ_of_forall
    rintro ⟨i,x⟩
    exact mem_iUnion.mpr ⟨i,x,rfl⟩
  have hdisj : Pairwise fun i j => Disjoint (s i) (s j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨x,rfl⟩ ⟨y,hy⟩
    exact hij (congrArg Sigma.fst hy).symm
  have hsum := integralTopFormOn_biUnion_finset g oS Finset.univ α s
    (fun i _ => isClosed_range_sigmaMk.measurableSet)
    (fun i _ j _ hij => hdisj hij)
    (fun _ _ => (integrable_topFormDensity g oS α).integrableOn)
  simp only [Finset.mem_univ,iUnion_true,hcover,integralTopFormOn_univ] at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  let hf := Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i
  let U := hf.image
  let F := Topology.diffeomorphRangeOfInjective hf sigma_mk_injective
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have hF : F.preservesOrientation (o i) (oS.restrictOpen U) := by
    intro x
    have hd : mfderiv I I F x = ContinuousLinearMap.id ℝ E := by
      rw [← Topology.mfderiv_subtypeVal_comp U F x]
      exact sigmaInclusion_derivative i x
    have he : (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
        LinearEquiv.refl ℝ E := by
      ext v
      exact congrArg (fun L : E →L[ℝ] E => L v) hd
    rw [he]
    change Orientation.map (Fin n) (LinearEquiv.refl ℝ E) ((o i).orientation x) =
      (o i).orientation x
    rw [Orientation.map_refl]
    rfl
  have hchange := integralTopForm_pullback (q i) (g.restrictOpen U) F
    (o i) (oS.restrictOpen U) hF
    (DifferentialForm.pullback (Subtype.val : U → Σ i, X i) contMDiff_subtype_val α)
  rw [← DifferentialForm.pullback_comp F F.contMDiff
    (Subtype.val : U → Σ i, X i) contMDiff_subtype_val α] at hchange
  rw [integralTopForm_restrictOpen g oS U α] at hchange
  exact hchange.symm

end IndexTheory
