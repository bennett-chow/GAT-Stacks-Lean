/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedRegularityModelTests
import RicciFlow.VolumeDichotomy.ClosedRegularityRebasedCharts
import RicciFlow.VolumeDichotomy.ClosedRegularityRowKernels
import RicciFlow.VolumeDichotomy.ClosedRegularityCylinder

/-! # Two-sided regularity on the shrinker for a compact model test -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open Function RicciFlow.Bamler.Structure
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

open RicciFlow.Bamler.Entropy
open scoped ENNReal

open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

private theorem riemannNorm_scale {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] (m : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    {c : ℝ} (hc : 0 < c) (y : X) :
    riemannNorm (scaleMetric c hc m) y = riemannNorm m y / c := by
  have he (G : SmoothRiemannianMetric 𝓘(ℝ, E) X) : riemannNorm G y = curvDerivNorm 0 G y := by
    rw [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq]
    rfl
  rw [he,he,curvDerivNorm_scaleMetric,pow_zero,mul_one]

/-- The original closed-source witness provides both regularity tests and
the full forward and backward curvature conclusion whenever one compact model
coordinate meets the strict integrated budget. The coordinate and scalar
budgets refer only to the shrinker. -/
theorem CandidateCanonicalLimitWitness.admissibleCylinder_of_compact_model_tests
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (h17 : BamlerUnitSplitStaticStatement E N) (hLu : PengLuConjugateKernelCompactness E M N)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, η < 1 → ∀ δ ∈ Ioo (0 : ℝ) 1,
    δ ≤ weakToStrongSplittingThreshold η → ∀ (q : ℝ) (hq : 0 < q) (l u v : ℝ) (p : M),
    let G := localSignScaledMetric hn q hq
    let H := Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)
    l ≤ -1 → H ⊆ Ioo l 0 → 2 / η ≤ splittingStart 0 η 1 - l →
    splittingEnd 0 η 1 ≤ u → u < v → v < 0 →
    (∀ t ∈ Icc u v, Integrable (metricScalarAt (G t)) (μ p (t/q))) →
    (∀ t ∈ Icc u v, (∫ x, metricScalarAt (G t) x ∂μ p (t/q)) ≤ η/4) →
    ∀ (w : ℝ → M → ℝ) (U : Set ℝ) (C : Set M), IsOpen U → H ⊆ U → IsCompact C →
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry w) (U ×ˢ univ) →
    (∀ t ∈ U, ∀ x ∉ C, w t x = 0) → ∀ τ : ℝ, 0 < τ →
    (∫⁻ t in H, ENNReal.ofReal (∫ x, unitCoordinateError G H w t x ∂μ p (t/q))) +
      ENNReal.ofReal τ * volume H ≤ ENNReal.ofReal δ →
    ∀ ρ : ℝ, 0 < ρ → Real.sqrt q * ρ < η → AdmissibleCurvatureCylinder hn p ρ := by
  let _ : CompactSpace N := ⟨W.source.closed⟩
  obtain ⟨A,hA,hrows⟩ := W.source.eventually_rebased_regular_kernel
  obtain ⟨η₀,h₀,happly⟩ := eventually_closed_curvature_of_compact_model_tests h17 hLu
    W.source.dimension μ hprob hmin A hA
  refine ⟨η₀,h₀,?_⟩
  intro η hη hη₁ δ hδ hsmall q hq l u v p G H hl hwin hpast hu huv hv hiR hR
    w U C hU hHU hC hw hz τ hτ hbudget ρ hρ hρη
  apply W.admissibleCurvatureCylinder_of_closed_rows p hρ
  intro a ha z hz₀ R hzwin
  have hac : 0 < 1-a := by linarith
  let c := q/(1-a)
  have hc : 0 < c := div_pos hq hac
  let s := c*(z-a)
  have hsa : a+s/c = z := by dsimp only [s]; field_simp; ring
  let σ := Real.sqrt q * ρ
  have hσ : 0 < σ := mul_pos (Real.sqrt_pos.mpr hq) hρ
  have hrad : Real.sqrt c * R = σ := by
    dsimp only [c,R,σ]
    rw [Real.sqrt_div hq.le]
    field_simp [(Real.sqrt_pos.mpr hac).ne']
  have htime : s ∈ Icc (-σ^2) (σ^2) := by
    rw [← hrad,mul_pow,Real.sq_sqrt hc.le]
    have hh := abs_le.mp hzwin
    dsimp only [s]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hh.1 hc.le],
      mul_le_mul_of_nonneg_left hh.2 hc.le⟩
  have hls : l ≤ s := by
    have hσ₁ : σ < 1 := hρη.trans hη₁
    nlinarith only [hl,htime.1,mul_self_lt_mul_self hσ.le hσ₁]
  let old := fun t : ℝ => a+(1-a)*(t/q)
  have hold (t : ℝ) : old t = a+t/c := by dsimp [old,c]; field_simp
  have hl₀ : l ≤ 0 := by linarith
  have holdl : old l ≤ a := by rw [hold]; linarith [div_nonpos_of_nonpos_of_nonneg hl₀ hc.le]
  let B := max (-(old l)) (-z)
  have hL : -B * 1 ≤ old l := by dsimp only [B]; linarith only [le_max_left (-(old l)) (-z)]
  have hZ : -B * 1 ≤ z := by dsimp only [B]; linarith only [le_max_right (-(old l)) (-z)]
  refine ⟨B,1,⟨hL.trans holdl,ha.le⟩,⟨hZ,hz₀⟩,?_⟩
  intro n
  have hspan : Icc (old l) (old 0) ⊆ (classicalSlab n).carrier :=
    (Icc_subset_Icc hL (by simpa only [hold,zero_div,add_zero] using ha.le)).trans
      (backwardMovingBall_background_subset_classicalSlab B 1)
  let D := (canonicalPoleDiffeomorph hn a).symm
  let i := fun j => (W.tail n).offset+j
  let Φ := fun j => recenteredComparisonMap D (W.commonMaps (i j))
  let K := fun j => rescaledKernel (Module.finrank ℝ E) W.source.interiorKernel
    (c*W.source.scale (i j)) (W.source.time (i j)+a/W.source.scale (i j))
  let g' := fun j t => scaleMetric c hc (W.closedComparisonMetric n j (old t))
  have cmp : InnerKernelComparison l 0 G g' Φ :=
    W.rebasedRegularityComparison n (by linarith : a < 1) hq hspan
  have hseq : Tendsto i atTop atTop := by
    simpa only [i,Nat.add_comm] using tendsto_add_atTop_nat (W.tail n).offset
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (hseq.eventually (hrows a c l ha.le hc hl))
  let m := fun j : ℕ => j₀+j
  have hm : Tendsto m atTop atTop := by simpa only [m,Nat.add_comm] using tendsto_add_atTop_nat j₀
  choose J S hmetric hsol hjOrd hjReg hreg hkernel hN using
    fun j : ℕ => hj₀ (m j) (Nat.le_add_right j₀ j)
  have heq (j : ℕ) : (S j).base.metric = g' (m j) := by
    funext t
    rw [hmetric]
    dsimp only [g']
    rw [hold]
    exact (W.rebasedRegularity_row_metric_eq n (m j) a c t hc).symm
  have cmp' : InnerKernelComparison l 0 G (fun j => (S j).base.metric) (fun j => Φ (m j)) := by
    refine ⟨cmp.reference,fun j => cmp.extensionMetric (m j),?_,?_⟩
    · intro C hC
      filter_upwards [hm.eventually (cmp.agrees C hC)] with j hj
      simpa only [heq] using hj
    · intro C hC k e he
      exact hm.eventually (cmp.jets C hC k e he)
  have hk' (j : ℕ) : IsEvolvingHeatKernel (S j).base.metric l 0 (K (m j)) := by
    rw [hmetric]; exact hkernel j
  have hN' : ∀ᶠ j in atTop, -A ≤ pointedNashEntropy (S j).base.metric (K (m j)) (-1) 0
      (Φ (m j) p) := Eventually.of_forall fun j => by rw [hmetric]; exact hN j _
  have hh := happly η hη hη₁ δ hδ hsmall q hq l u v p J S (fun j => Φ (m j))
    (fun j => K (m j)) hsol hjOrd hjReg (fun j t ht => hreg j t ht.1
      (add_nonpos ha.le (div_nonpos_of_nonpos_of_nonneg ht.2 hc.le))) hk' cmp' hN'
    hwin hpast hu huv hv hiR hR w U C hU hHU hC hw hz τ hτ hbudget
  obtain ⟨k,hk⟩ := eventually_atTop.mp hh
  apply frequently_atTop.mpr
  intro b
  let j := max k b
  refine ⟨m j,(le_max_right k b).trans (Nat.le_add_left j j₀),?_⟩
  have hj := hk j (le_max_left k b) σ ⟨hσ,hρη⟩ s ((J j).regular_subset
    (hreg j s hls (by rwa [hsa]))) htime
  rw [heq] at hj
  dsimp only [g'] at hj
  rw [hold 0,zero_div,add_zero,hold s,hsa,← hrad,
    DifferentialGeometry.riemannianBallOf_scaleMetric] at hj
  intro y hy
  have hh' := hj y hy
  rw [riemannNorm_scale] at hh'
  apply (div_le_iff₀ hc).mp hh' |>.trans_eq
  rw [mul_inv_rev,mul_pow,inv_pow,inv_pow,Real.sq_sqrt hc.le]
  field_simp

end RicciFlow.VolumeDichotomy
