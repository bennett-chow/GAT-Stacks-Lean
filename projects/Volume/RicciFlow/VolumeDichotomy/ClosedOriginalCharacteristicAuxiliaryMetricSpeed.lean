/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientChartDistinguishedGradientBound
import RicciFlow.VolumeDichotomy.ClosedOriginalCanonicalCharacteristicTransport
/-! # The speed of the physical characteristic for the actual parabolic auxiliary metrics -/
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

set_option backward.isDefEq.respectTransparency false in
/-- For every positive clock coefficient, the prescribed chart metrics construct one
auxiliary spacetime metric. In that metric the spatial contribution to the squared
speed of the actual characteristic is bounded by the anchored potential divided by age. -/
theorem original_characteristic_auxiliary_metric_speed_bound
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (c : ℝ) (positive : 0 < c) :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full (hdim.symm ▸ conc)).ordConnected_times none
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let hC := (P.original_strict_past_setting full (hdim.symm ▸ conc)).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
    let F := coveredDistinguishedPotential R ord A n W
    ∃ G : SmoothRiemannianMetric J X,
      (∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier)
        (v w : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) p),
        let e := φ.toCoveredRegularSpacetime hφ hn
        G.inner (e p) (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p v)
          (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p w) =
            c*v.1*w.1 + (φ.metric p.1).inner p.2 v.2 w.2) ∧
      ∀ (Z : (p : X) → TangentSpace J p),
        (∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
          (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
          let e := φ.toCoveredRegularSpacetime hφ hn
          Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
            (1,-gradientFun (φ.metric p.1) (fun y => F (e (p.1,y))) p.2)) →
        ∀ z, (0-CoveredSpacetime.clock z) * (G.inner z (Z z) (Z z) - c) ≤ F z := by
  intro R ord n A X J hC F
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
  let : SecondCountableTopology R.flow.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected (F := R.flow) ord
      (P.originalOpenPairs_nontrivial full none)
  let : SecondCountableTopology (P.originalOpenPairs (Option.map σ none)).flow.regularPart :=
    inferInstanceAs (SecondCountableTopology R.flow.regularPart)
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ η ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible η := by
    rintro _ ⟨ψ,_,rfl⟩ _ ⟨η,_,rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      hC.transitionsTimeIndependent η
  obtain ⟨G,metric⟩ :=
    CoveredSpacetime.exists_characteristicProductMetric (n := n) compat c positive
  refine ⟨G,fun φ hφ hn p => metric φ.toRegularPartChart (mem_image_of_mem _ hφ) hn p,?_⟩
  intro Z field z
  obtain ⟨_,⟨i,rfl⟩,hn,p,rfl⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
  let φ := (K i).lim
  let e := φ.toCoveredRegularSpacetime (A := A) (mem_range_self i) hn
  let f (y : φ.Carrier) := F (e (p.1,y))
  let g := φ.metric p.1
  let V : Opens φ.Carrier := ⊤
  let : SecondCountableTopology φ.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin φ.dim)) _
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) _
  let : SigmaCompactSpace V := inferInstance
  let x : V := ⟨p.2,mem_univ _⟩
  have ht : (p.1 : ℝ) ∈ interior φ.times := interior_mono (fun _ h => h.1) p.1.property
  have sf := covered_distinguished_potential_joint_smooth R ord A n hC inter_subset_left W
  have se := φ.toRegularPartChart.contMDiff_toCoveredSpacetime compat
    (mem_image_of_mem _ (mem_range_self i : φ ∈ A)) hn
  have si : ContMDiff (𝓡 φ.dim) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞
      (fun y : φ.Carrier => (p.1,y)) := contMDiff_const.prodMk contMDiff_id
  have smooth : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ f := sf.comp (se.comp si)
  have bound := P.ancient_chart_distinguished_age_gradient_bound hdim full pole conc h17 hthree
    hε good W anchor σ hσ (K i) V ht x
  let k := pullFun φ id (nonterminalDensity ord R.conjugate)
  let fv (y : V) := -Real.log (k (p.1,y.val)) - (n : ℝ)/2*Real.log (4*Real.pi*(0-p.1)) - W
  change (0-(p.1 : ℝ))*normGradSqFun (g.restrictOpen V) fv x ≤ fv x at bound
  have same : fv = f ∘ Subtype.val := by
    funext y
    dsimp only [fv,k,SmoothConvergence.pullFun]
    rw [dite_eq_left (interior_subset ht)]
    rfl
  have energy := normGradSqFun_localPull g (Subtype.val : V → φ.Carrier)
    (isLocalDiffeomorph_subtype_val V) f x (smooth.mdifferentiableAt (by simp))
  rw [localPullMetric_subtype_val] at energy
  rw [same,energy] at bound
  let v := gradientFun g f p.2
  have vel := field φ (mem_range_self i) hn p
  have met := metric φ.toRegularPartChart (mem_image_of_mem _ (mem_range_self i : φ ∈ A)) hn p
    (1,-v) (1,-v)
  have speed : G.inner (e p) (Z (e p)) (Z (e p)) = c + normGradSqFun g f p.2 := by
    let Jφ := (𝓘(ℝ)).prod (𝓡 φ.dim)
    change Z (e p) = mfderiv Jφ J e p (1,-v) at vel
    change G.inner (e p) (mfderiv Jφ J e p (1,-v)) (mfderiv Jφ J e p (1,-v)) =
      c * (1 : ℝ) * 1 + g.inner p.2 (-v) (-v) at met
    rw [vel]
    calc
      _ = c + g.inner p.2 (-v) (-v) := by simpa only [mul_one] using met
      _ = c + g.inner p.2 v v := by
        have negLeft := DFunLike.congr_fun (map_neg (g.inner p.2) v) v
        have negRight := map_neg (g.inner p.2 (-v)) v
        change g.inner p.2 (-v) v = -(g.inner p.2 v v) at negLeft
        rw [negRight,negLeft,neg_neg]
      _ = _ := rfl
  change (0-(p.1 : ℝ))*(G.inner (e p) (Z (e p)) (Z (e p))-c) ≤ f p.2
  rw [speed,add_sub_cancel_left]
  exact bound

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
