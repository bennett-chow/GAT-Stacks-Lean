/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedRegularityAlmostStatic
import RicciFlow.VolumeDichotomy.ClosedRegularityWeakSplitting
import RicciFlow.VolumeDichotomy.RegularityUnitCoordinate

/-! # Bamler curvature control on closed approximators of a unit-scale model -/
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

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Bamler.Entropy
open scoped ENNReal

/-- Before spatial localization the full residual plus Gram error of the
rescaled coordinate has the original integrated budget on each smaller
test interval. No time-slice supremum for the Gram error is needed. -/
theorem SingleHeatCoordinateTest.unit_error_budget {ν : ℝ → Measure M} {ε r a b : ℝ}
    {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn ν ε r Y) (hab : a < b)
    (hwin : Icc a b ⊆ Icc (-ε⁻¹) (-ε)) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let v := fun t x => r⁻¹ * Y (t/q) x
    (∫⁻ t in Icc a b, ENNReal.ofReal
      (∫ x, unitCoordinateError G (Icc a b) v t x ∂ν (t/q))) ≤ ENNReal.ofReal ε := by
  intro q G v
  obtain ⟨hunit,hint⟩ := hY.unit_tests
  let J := Icc (-ε⁻¹) (-ε)
  let J' := Icc (-ε⁻¹*r^2) (-ε*r^2)
  let F := fun s => ∫ x, |normGradSqFun (scalarCanonicalMetric hn s) (Y s) x - 1| ∂ν s
  let F' := fun t => ∫ x, |normGradSqFun (G t) (v t) x - 1| ∂ν (t/q)
  have he (t : ℝ) (ht : t ∈ J) : F' t = F (t/q) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => congrArg (fun z : ℝ => |z-1|) ((hunit t ht).2 x).2
  have hmap {t : ℝ} (ht : t ∈ J) : t/q ∈ J' := by
    rw [show t/q = t*r^2 by dsimp only [q]; rw [div_inv_eq_mul]]
    exact ⟨mul_le_mul_of_nonneg_right ht.1 (sq_nonneg _),mul_le_mul_of_nonneg_right ht.2
      (sq_nonneg _)⟩
  have hi : Integrable (J'.indicator F) := (integrable_indicator_iff measurableSet_Icc).mpr
    hY.defect_time_integrable
  have hiq := hi.comp_div (inv_ne_zero (sq_pos_of_pos hY.radius_pos).ne')
  have hi' : IntegrableOn F' J := hiq.integrableOn.congr_fun
    (fun t ht => (indicator_of_mem (hmap ht) F).trans (he t ht).symm) measurableSet_Icc
  have herror (t : ℝ) (ht : t ∈ Icc a b) (x : M) :
      unitCoordinateError G (Icc a b) v t x = |normGradSqFun (G t) (v t) x - 1| := by
    have hh := (((hunit t (hwin ht)).2 x).1.hasDerivWithinAt).derivWithin
      ((uniqueDiffOn_Icc hab) t ht)
    change derivWithin (fun s => v s x) (Icc a b) t =
      laplacian (LeviCivita (G t)) (G t) (v t) x at hh
    simp only [unitCoordinateError,hh,sub_self,abs_zero,zero_add]
  calc
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal (F' t) := lintegral_congr_ae
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => congrArg ENNReal.ofReal
        (integral_congr_ae (Eventually.of_forall (herror t ht))))
    _ ≤ ∫⁻ t in J, ENNReal.ofReal (F' t) := lintegral_mono_set hwin
    _ = ENNReal.ofReal (∫ t in J, F' t) := (ofReal_integral_eq_lintegral_ofReal hi'
      (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hint

omit [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- A strict integrated compact-coordinate budget and a bound on the later
model scalar means give curvature bounds on the closed rows, including the
part of each row's time interval after the pole. -/
theorem eventually_closed_curvature_of_compact_model_tests [CompactSpace N]
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hLu : PengLuConjugateKernelCompactness E M N) (hdim : Module.finrank ℝ E = 4)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, η < 1 → ∀ δ ∈ Ioo (0 : ℝ) 1,
    δ ≤ weakToStrongSplittingThreshold η → ∀ (q : ℝ) (hq : 0 < q) (l u v : ℝ) (p : M)
    (J : ℕ → RealTimeInterval) (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := N) (J j))
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (K : ℕ → KernelFunction N),
    let G := localSignScaledMetric hn q hq
    let H := Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)
    (∀ j, IsSolutionOn (S j)) → (∀ j, (J j).carrier.OrdConnected) →
    (∀ j, interior (J j).carrier ⊆ (J j).regular) → (∀ j, Icc l 0 ⊆ (J j).regular) →
    (∀ j, IsEvolvingHeatKernel (S j).base.metric l 0 (K j)) →
    InnerKernelComparison l 0 G (fun j => (S j).base.metric) Φ →
    (∀ᶠ j in atTop, -A ≤ pointedNashEntropy (S j).base.metric (K j) (-1) 0 (Φ j p)) →
    H ⊆ Ioo l 0 → 2 / η ≤ splittingStart 0 η 1 - l → splittingEnd 0 η 1 ≤ u →
    u < v → v < 0 →
    (∀ t ∈ Icc u v, Integrable (metricScalarAt (G t)) (μ p (t/q))) →
    (∀ t ∈ Icc u v, (∫ x, metricScalarAt (G t) x ∂μ p (t/q)) ≤ η/4) →
    ∀ (w : ℝ → M → ℝ) (U : Set ℝ) (C : Set M), IsOpen U → H ⊆ U → IsCompact C →
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry w) (U ×ˢ univ) →
    (∀ t ∈ U, ∀ x ∉ C, w t x = 0) → ∀ τ : ℝ, 0 < τ →
    (∫⁻ t in H, ENNReal.ofReal (∫ x, unitCoordinateError G H w t x ∂μ p (t/q))) +
      ENNReal.ofReal τ * volume H ≤ ENNReal.ofReal δ →
    ∀ᶠ j in atTop, ∀ ρ ∈ Ioo 0 η, ∀ s ∈ (J j).carrier, s ∈ Icc (-ρ^2) (ρ^2) →
      ∀ y ∈ riemannianBallOf ((S j).base.metric 0) (Φ j p) ρ,
        riemannNorm ((S j).base.metric s) y ≤ (ρ⁻¹)^2 := by
  obtain ⟨η₀,h₀,happly⟩ := h17 hdim A hA
  refine ⟨η₀,h₀,?_⟩
  intro η hη hη₁ δ hδ hsmall q hq l u v p J S Φ K G H hS hJ hJreg hslab hK cmp hN hwin
    hpast hu huv hv hiR hR w U C hU hHU hC hw hz τ hτ hbudget
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let h := fun j => (S j).base.metric
  have ht := hwin ⟨le_rfl,(splitting_time_order (T := (0:ℝ)) hδ.1 hδ.2 zero_lt_one).1.le⟩
  have hl := ht.1.trans ht.2
  have hsrc (j : ℕ) := nativeRicciFlowOn_of_solutionOn_regular_subset _ (hS j) (hslab j)
  have hsm (j : ℕ) := (hsrc j).locallySmooth l ⟨le_rfl,hl.le⟩ 0 ⟨hl.le,le_rfl⟩ hl.le
  have hker (j : ℕ) (s : ℝ) (hs : s ∈ Ioo l 0) := (hK j).restrict (hsm j) hs.1.le hs.2 le_rfl
  obtain ⟨k,hk,hraw⟩ := CandidateCanonicalLimitWitness.kernel_uniform_at_zero_of_comparison
    hLu μ hprob hmin hq hl h Φ K hsrc hker cmp p
  let D := RealTimeInterval.infiniteOpen q 0 hq
  have hsol := scalarBlowupMetric_isSolutionOn hn hq D (fun _ ht => ht)
  have hreg : Icc l 0 ⊆ D.regular := fun _ hs => hs.2.trans_lt hq
  have hweak := cmp.weaklySplit_of_integrated_compact_coordinate hdim hδ G h Φ K
    (nativeRicciFlowOn_of_solutionOn_regular_subset _ hsol hreg)
    (fun j => hker j _ ht) p _ (fun s => hprob p (s/q)) k hk hC w hU hw hz hwin hHU
    (hraw C hC _ _ hwin) τ hτ hbudget
  have hstatic := eventually_almostStatic_of_model_scalar_means hLu hdim μ hprob hmin hq p
    ⟨hη.1,hη₁⟩ hpast hu huv hv J S hS hslab Φ K hK cmp hiR hR
  have ha : l ≤ splittingStart 0 η 1 := by linarith [div_pos (by norm_num : (0:ℝ) < 2) hη.1]
  filter_upwards [hweak,hstatic,hN] with j hj hst hentropy
  have hstrong := hj.isStronglySplit_ricciFlow (hS j) (hK j) (hsm j)
    (Ioo_subset_Icc_self.trans (hslab j)) ht.1.le le_rfl hη.1 hδ.1 zero_lt_one hsmall
  simpa only [zero_sub,zero_add] using happly η hη (S j) (hS j) (hJ j) (hJreg j) (K j)
    l 0 (Φ j p) ha (hK j) (by simpa only [zero_sub] using hentropy) hstrong hst

end RicciFlow.VolumeDichotomy
