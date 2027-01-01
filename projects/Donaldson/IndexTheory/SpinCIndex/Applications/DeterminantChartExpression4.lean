import IndexTheory.SpinCIndex.Applications.DeterminantChartConnection4
import IndexTheory.SpinCIndex.Applications.ComplexCutoffForm

/-! Full product-chart angular formula and the actual smooth connection-difference primitive. Its value is the radial cutoff times the original base connection, hence it vanishes on the whole chart exterior. No integral Thom comparison is assumed. -/

noncomputable section
open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.DeterminantChartExpression4
open IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry
open DeterminantLocalChart4 DeterminantAngularSmooth4 DeterminantGlobalAngular4
open DeterminantAngularManifoldPullback4 DeterminantTotalSpaceGeometry4
open DeterminantChartConnection4 DeterminantAngularCutoff4
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
local notation "IT" => I.prod 𝓘(ℝ, ℂ)

theorem angularCovector_chart (i : ι) (p : chartBase C i × ℂ)
    (v : TangentSpace IT p) (hz : p.2 ≠ 0) :
    angularCovector A (chartEmbedding C i p)
      (mfderiv IT IT (chartEmbedding C i) p v) =
      ComplexAngularCovector.angularCovector p.2 v.2 +
        localConnectionForm A g q RA i p.1 ![v.1] := by
  have hp : (fun y => (chartEmbedding C i y).proj) =
      (Subtype.val : chartBase C i → M) ∘ Prod.fst :=
    funext fun y => chartEmbedding_proj C i y
  have hc : (fun y => (C.determinantCore.localTriv i (chartEmbedding C i y)).2) =
      (Prod.snd : chartBase C i × ℂ → ℂ) :=
    funext fun y => congrArg Prod.snd (chartEmbedding_localTriv C i y)
  have hz' : (chartEmbedding C i p).snd ≠ 0 := by
    apply norm_pos_iff.mp
    rw [chartEmbedding_norm]
    exact norm_pos_iff.mpr hz
  have h := angularCovector_manifold_pullback A i (chartEmbedding_contMDiff C i p)
    (by rw [chartEmbedding_proj]; exact p.1.property) hz'
  have he := congrArg (fun L => L v) h
  have hd := mfderiv_comp p
    ((contMDiff_subtype_val (n := ∞) (I := I) (U := chartBase C i) p.1).mdifferentiableAt (by simp))
    (mdifferentiableAt_fst (I := I) (I' := 𝓘(ℝ, ℂ)))
  rw [mfderiv_fst] at hd
  erw [hc, mvfderiv, mfderiv_snd, hp, hd, chartEmbedding_localTriv, chartEmbedding_proj] at he
  rw [localConnectionForm_apply]
  exact he

/-- Full chart formula, retaining the base connection term as well as the fiber term. -/
theorem complementaryAngularForm_chart_apply (i : ι) (p : chartBase C i × ℂ)
    (v : Fin 1 → TangentSpace IT p) :
    DifferentialForm.pullback (chartEmbedding C i) (chartEmbedding_contMDiff C i)
      (complementaryAngularForm A g q RA) p v =
      (1 - ComplexCutoffForm.radialCutoff p.2) *
        (ComplexAngularCovector.angularCovector p.2 (v 0).2 +
          localConnectionForm A g q RA i p.1 ![(v 0).1]) := by
  change (1 - fiberCutoff C (chartEmbedding C i p)) *
      angularCovector A (chartEmbedding C i p)
        (mfderiv IT IT (chartEmbedding C i) p (v 0)) = _
  rw [chartEmbedding_cutoff]
  change (1 - ComplexCutoffForm.radialCutoff p.2) * _ = _
  by_cases hz : p.2 = 0
  · rw [hz, ComplexCutoffForm.radialCutoff_eventually_one.eq_of_nhds,
      sub_self, zero_mul, zero_mul]
  · rw [angularCovector_chart A g q RA i p (v 0) hz]

/-- The smooth connection-difference primitive on the WHOLE original chart product. -/
def chartPrimitive (i : ι) : DifferentialForm IT (chartBase C i × ℂ) 1 :=
  DifferentialForm.pullback Prod.fst contMDiff_fst (localConnectionForm A g q RA i) -
    DifferentialForm.pullback (chartEmbedding C i) (chartEmbedding_contMDiff C i)
      (complementaryAngularForm A g q RA) +
    DifferentialForm.pullback Prod.snd contMDiff_snd ComplexCutoffForm.complementaryForm

/-- The actual primitive is rho times the original base connection form. -/
theorem chartPrimitive_apply (i : ι) (p : chartBase C i × ℂ)
    (v : Fin 1 → TangentSpace IT p) :
    chartPrimitive A g q RA i p v = ComplexCutoffForm.radialCutoff p.2 *
      localConnectionForm A g q RA i p.1 ![(v 0).1] := by
  have hv : (fun j => mfderiv IT I (Prod.fst : chartBase C i × ℂ → chartBase C i) p (v j)) =
      ![(v 0).1] := by
    funext j
    fin_cases j
    rw [mfderiv_fst]
    rfl
  rw [chartPrimitive, DifferentialForm.add_apply, DifferentialForm.sub_apply]
  change localConnectionForm A g q RA i p.1
      (fun j => mfderiv IT I Prod.fst p (v j)) + (-1 : ℝ) *
    (DifferentialForm.pullback (chartEmbedding C i) (chartEmbedding_contMDiff C i)
      (complementaryAngularForm A g q RA) p v) +
    ComplexCutoffForm.complementaryForm p.2
      (fun j => mfderiv IT 𝓘(ℝ, ℂ) Prod.snd p (v j)) = _
  rw [hv, complementaryAngularForm_chart_apply, ComplexCutoffForm.complementaryForm_apply,
    mfderiv_snd]
  let a : ℝ := localConnectionForm A g q RA i p.1 ![(v 0).1]
  let b : ℝ := ComplexAngularCovector.angularCovector p.2 (v 0).2
  let r : ℝ := ComplexCutoffForm.radialCutoff p.2
  change a + (-1 : ℝ) * ((1 - r) * (b + a)) + (1 - r) * b = r * a
  ring

/-- The actual connection primitive vanishes on the whole chart exterior. -/
theorem chartPrimitive_vanishes (i : ι) (p : chartBase C i × ℂ) (hp : 2 < ‖p.2‖) :
    chartPrimitive A g q RA i p = 0 := by
  have hρ : ComplexCutoffForm.radialCutoff p.2 = 0 := by
    apply normSquareCutoff.zero_of_le_dist
    change 4 ≤ dist (‖p.2‖ ^ 2) (0 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  ext v
  rw [chartPrimitive_apply, hρ, zero_mul]
  rfl

end IndexTheory.SpinCIndex.DeterminantChartExpression4
