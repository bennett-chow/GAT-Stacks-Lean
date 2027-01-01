/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCanonicalCharacteristicTransport
import RicciFlow.VolumeDichotomy.ClosedAncientChartSignedCharacteristicMetric
import RicciFlow.VolumeDichotomy.ClosedPhysicalVerticalMetricOnNativeChart
import RicciFlow.VolumeDichotomy.ClosedMaximalCharacteristicVerticalHomothety
/-! # The original maximal characteristic is a homothety on every vertical tangent plane -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- For the actual original distinguished potential, the unit-clock characteristic
scales the metric on the entire tangent space of the clock fiber at every surviving
time. The endpoints can be separated by arbitrarily many prescribed charts. -/
theorem original_maximal_characteristic_scales_vertical_metric
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full conc).ordConnected_times none
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c := (P.original_strict_past_setting full conc).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    ∀ (G : SmoothRiemannianMetric J X) (_ : CoveredSpacetime.HasTimeProductMetric G)
      (Z : (p : X) → TangentSpace J p)
      (_ : ContMDiff J J.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle J X)))
      (_ : ∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1)
      (_ : ∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2))
      (x : X) (v w : TangentSpace J x),
      mvfderiv J CoveredSpacetime.clock x v = 0 → mvfderiv J CoveredSpacetime.clock x w = 0 →
      ∀ r ∈ maximalIntegralCurveInterval Z x,
        let Ψ (y : X) := maximalIntegralCurve Z y r
        G.inner (Ψ x) (mfderiv J J Ψ x v) (mfderiv J J Ψ x w) =
          (-CoveredSpacetime.clock (Ψ x))/(-CoveredSpacetime.clock x) * G.inner x v w := by
  intro R ord n A X J c F G hG Z sZ unit field
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  let clock := CoveredSpacetime.clock (A := RegularChart.toRegularPartChart '' A) (n := n)
  have sClock := CoveredRegularSpacetime.contMDiff_clock (A := A) (n := n) c
  have past (z : X) : clock z < 0 := (interior_subset z.property.1).1
  apply maximal_characteristic_vertical_metric_scaling_of_local Z sZ clock sClock unit past G
  intro z
  obtain ⟨_,⟨i,rfl⟩,hn,p,rfl⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
  let φ := (K i).lim
  let χ := φ.toCoveredRegularSpacetime (A := A) (mem_range_self i) hn
  let T := φ.toRegularPartChart.interiorTimeDomain
  obtain ⟨l,u,slab,wide⟩ := mem_nhds_iff_exists_Ioo_subset.mp (T.isOpen.mem_nhds p.1.property)
  obtain ⟨a,la,as'⟩ := exists_between slab.1
  obtain ⟨b,sb,bu⟩ := exists_between slab.2
  have ab := as'.trans sb
  have chartBand : Ioo l u ⊆ interior φ.times :=
    wide.trans (interior_mono (fun _ h => h.1))
  let V : Opens φ.Carrier := ⊤
  let : SecondCountableTopology φ.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin φ.dim)) _
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) _
  let : SigmaCompactSpace V := inferInstance
  let x : V := ⟨p.2,mem_univ _⟩
  let k := pullFun φ id (nonterminalDensity ord R.conjugate)
  let f (q : ℝ) (y : φ.Carrier) := -Real.log (k (q,y)) - (n : ℝ)/2 * Real.log (4*Real.pi*(0-q))-W
  have actual (q : T) (y : φ.Carrier) : F (χ (q,y)) = f q y := by
    have adm : (q : ℝ) ∈ φ.times := (interior_subset q.property).1
    change _ = -Real.log (pullFun φ id (nonterminalDensity ord R.conjugate) (q,y)) - _ - W
    rw [SmoothConvergence.pullFun,dite_eq_left adm]
    rfl
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ η ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible η := by
    rintro _ ⟨ψ,_,rfl⟩ _ ⟨η,_,rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      c.transitionsTimeIndependent η
  have sf := covered_distinguished_potential_joint_smooth R ord A n c inter_subset_left W
  have smooth (q : ℝ) (hq : q ∈ Ioo a b) : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (f q) := by
    let t : T := ⟨q,wide ⟨la.trans hq.1,hq.2.trans bu⟩⟩
    let inc (y : φ.Carrier) := (t,y)
    have si : ContMDiff (𝓡 φ.dim) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞ inc :=
      contMDiff_const.prodMk contMDiff_id
    have se := φ.toRegularPartChart.contMDiff_toCoveredSpacetime compat
      (mem_image_of_mem _ (mem_range_self i : φ ∈ A)) hn
    have eq : F ∘ (χ ∘ inc) = f q := funext (actual t)
    rw [← eq]
    exact sf.comp (se.comp si)
  obtain ⟨Y,sY,unitY,vel,scale⟩ := P.ancient_chart_exists_characteristic_with_signed_metric_scaling
    full conc vanish good W σ hσ (K i) V la ab.le bu chartBand
  have physical (q : T × φ.Carrier) : Z (χ q) =
      mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J χ q (1,-gradientFun (φ.metric q.1) (f q.1) q.2) := by
    have law := field φ (mem_range_self i) hn q
    have eq : (fun y => F (χ (q.1,y))) = f q.1 := funext (actual q.1)
    change Z (χ q) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J χ q
      (1,-gradientFun (φ.metric q.1) (fun y => F (χ (q.1,y))) q.2) at law
    rw [eq] at law
    exact law
  intro v w vv ww
  have germ := vertical_metric_germ_on_native_characteristic_chart c φ (mem_range_self i) hn V
    la ab.le bu wide f smooth G hG Z sZ physical Y sY unitY vel p.1 ⟨as',sb⟩ x
    (fun t ht => scale p.1 ⟨as'.le,sb.le⟩ t ht x) v w vv ww
  have start : clock (χ p) = (p.1 : ℝ) := rfl
  let origin := χ p
  have zero := zero_mem_maximalIntegralCurveInterval (sZ.of_le (by simp) origin)
  filter_upwards [germ,isOpen_maximalIntegralCurveInterval.mem_nhds zero] with r eq hr
  have ct := maximal_characteristic_physical_clock Z sZ clock sClock unit origin hr
  have negS := (past origin).ne
  have negT := (past (maximalIntegralCurve Z origin r)).ne
  dsimp only at eq ⊢
  change G.inner _ _ _ / (-clock (maximalIntegralCurve Z origin r)) =
    G.inner origin v w / (-clock origin)
  rw [eq,ct,show clock origin = (p.1 : ℝ) from start]
  rw [ct,start] at negT
  rw [start] at negS
  field_simp [negS,negT]
  ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
