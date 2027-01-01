/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.QuotientLimit
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.EuclideanCover
import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.Catalogue
import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.OriginalCone
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.PinchedLimits
import RicciFlow.CheegerNaber2015.CodimensionTwo.Noncollapse

/-! Smooth canonically parameterized quotient annuli on original pinched volume windows. -/
noncomputable section
open Manifold Filter Set Metric MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure DifferentialGeometry.Geometry
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- The intrinsic marked shell approximation and its actual Cartesian metric and first
derivative on the full lifted closed annulus. The local coefficients are measured in
the Euclidean operator norm after rescaling the original metric. -/
structure IsMarkedC1RoundShellApproximation {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 4) ∞ M] (Q : RoundSphereQuotient E 3)
    (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (a b ε : ℝ)
    (e : PartialDiffeomorph J (𝓡 4) (Metric.SplitCone.positiveRadius × Q.Q) M ∞) : Prop
    extends IsMarkedRoundShellApproximation Q g p a b ε e where
  cartesian : ∀ x : E, a ≤ ‖x‖ → ‖x‖ ≤ b →
    ‖pullbackMetricCoefficients g (e ∘ roundShellCover Q) x - cartesianFlatMetric‖ < ε ∧
    ‖fderiv ℝ (pullbackMetricCoefficients g (e ∘ roundShellCover Q)) x‖ < ε

/-- The same bounded finite catalogue gives genuine smooth shell diffeomorphisms. Both
the model annulus and the original annulus are covered, their radial labels agree up to
the prescribed error, and the full bilinear pullback error is controlled intrinsically. -/
theorem exists_C1_roundShell_embeddings_of_pinched_volume_window {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0,0} E 3),
      (∀ Q ∈ models,
        (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤ euclideanUnitBallVolume 4) ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → ∀ ε : ℝ, 0 < ε →
      ∃ L η t : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < t ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ (s : ℝ) (hs : 0 < s), s ≤ t →
      logVolumeRatio g 1 x (L*s) - logVolumeRatio g 1 x (s/L) ≤ η →
      ∃ Q ∈ models, ∃ e : PartialDiffeomorph J (𝓡 4) (Metric.SplitCone.positiveRadius × Q.Q) M ∞,
        IsMarkedC1RoundShellApproximation Q (scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g)
          x a b ε e := by
  classical
  let v' := Real.exp (-6) / 4^4 * v
  have hv' : 0 < v' := by dsimp [v']; positivity
  obtain ⟨models,hm,hcov⟩ := exists_finite_round_links_of_group_order hv'
  refine ⟨models,hm,?_⟩
  intro a b ha hab ε hε
  by_contra! hbad
  let L (i : ℕ) := (i : ℝ) + 1
  let d (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hL i : 1 ≤ L i := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hd i : 0 < d i := by dsimp [d]; positivity
  have hd₁ i : d i ≤ 1 := by
    dsimp [d]; rw [div_le_one (by positivity)]; exact hL i
  have hd₀ : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hL' : Tendsto L atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose M top ch sm sep sepT sig conn g hg hRic p hvol x hx s hs hsd hpin hfail using
    fun i => hbad (L i) (d i) (d i) (hL i) (hd i) (hd i)
  let : ∀ i, TopologicalSpace (M i) := top
  let : ∀ i, ChartedSpace E (M i) := ch
  let : ∀ i, IsManifold (𝓡 4) ∞ (M i) := sm
  let : ∀ i, T2Space (M i) := sep
  let : ∀ i, T2Space (TangentBundle (𝓡 4) (M i)) := sepT
  let : ∀ i, SigmaCompactSpace (M i) := sig
  let : ∀ i, ConnectedSpace (M i) := conn
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let G i := scaleMetric ((s i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hs i))) (g i)
  have hG i : RiemannianMetricComplete (G i) := (hg i).scaleMetric _ _
  have hs₁ i : s i ≤ 1 := (hsd i).trans (hd₁ i)
  have hs₀ : Tendsto s atTop (𝓝 0) := squeeze_zero (fun i => (hs i).le) hsd hd₀
  have hl i := ricciBoundedBelow_of_metricRicci_norm_le _ 3 (hRic i)
  obtain ⟨φ, Z, mZ, cZ, hφ, H⟩ := exists_conical_blowup_of_pinched_volume_windows
    M g hg hl x hs hs₁ hs₀ hL' hd₀ hpin
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (G i).toPseudoMetricSpace
  have hGric i z : Real.sqrt (normSq0S (G i) z 2 (metricRicciAt (G i) z)) ≤ s i^2*3 := by
    dsimp only [G]; rw [metricRicci_norm_scale]
    simpa only [inv_pow, inv_inv] using mul_le_mul_of_nonneg_left (hRic i z) (sq_nonneg (s i))
  have hVG i : ENNReal.ofReal v' ≤ riemannianVolumeMeasure (𝓡 4) (M i) (G i)
      (riemannianBallOf (G i) (x i) 1) := by
    have hvi := (ENNReal.ofReal_le_ofReal (hvol i)).trans ENNReal.ofReal_toReal_le
    have hvG := rescaled_volume_ball_lower_of_moving_center (g i) (hg i) (p i)
      hvi (by simpa using hl i) (hx i) (hs i) zero_lt_one (by linarith [hs₁ i])
    norm_num [v', G, movingCenterVolumeConstant] at hvG ⊢
    rwa [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-6) / 256)]
  have hκ : Tendsto (fun i => s i ^ 2 * 3) atTop (𝓝 0) := by simpa using (hs₀.pow 2).mul_const 3
  obtain ⟨S,Q,e,he,hQ,_,_⟩ := exists_bounded_round_group_of_cone_limit
    (fun i => M (φ i)) (fun i => G (φ i)) (fun i => hG _) (fun i => x (φ i))
    (hκ.comp hφ.tendsto_atTop) (.of_forall (fun i => hGric _)) hv'
    (.of_forall (fun i => hVG _)) H
  let := S.linkAtlas
  let := S.linkManifold
  obtain ⟨D,hD,f,hf⟩ := hcov Q hQ
  have hlink : Diffeomorph.pullbackMetricCross D.gQuot (e.trans f) = S.linkMetric := by
    rw [← Diffeomorph.pullbackMetricCross_trans,hf,he]
  obtain ⟨τ,hτ,F,hC1,hF⟩ := exists_marked_C1_roundShell_subsequence (fun i => M (φ i))
    (fun i => G (φ i)) (fun i => hG _) (fun i => x (φ i)) (hκ.comp hφ.tendsto_atTop)
    (.of_forall (fun i => hGric _)) hv' S D ha hab (e.trans f) hlink
    (.of_forall (fun i => hVG _)) H
  let K := {z : E | a ≤ ‖z‖} ∩ closedBall 0 b
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const
    continuous_norm)
  have hp : K ⊆ (Metric.SplitCone.puncturedFourSpace : Set E) := fun z hz =>
    norm_ne_zero_iff.mp (ha.trans_le hz.1).ne'
  have hmap : MapsTo (roundShellCover D) K (roundShell D a b) := by
    intro z hz
    change a ≤ (roundShellCover D z).1.val ∧ (roundShellCover D z).1.val ≤ b
    rw [roundShellCover_radius D (x := z) (hp hz)]
    exact ⟨hz.1,by simpa using hz.2⟩
  obtain ⟨hG,hDG⟩ := hC1 (roundShellCover D) _ _ Metric.SplitCone.puncturedFourSpace.isOpen
    (roundShellCover_smooth D) hc hp hmap
  obtain ⟨i,hi,hg',hdg⟩ := ((hF ε hε).and ((Metric.tendstoUniformlyOn_iff.mp hG ε hε).and
    (Metric.tendstoUniformlyOn_iff.mp hDG ε hε))).exists
  apply hfail (φ (τ i)) D hD (F i)
  refine ⟨hi,fun x hx hx' => ?_⟩
  have hK : x ∈ K := ⟨hx,by simpa using hx'⟩
  have he := hg' x hK
  have hde := hdg x hK
  rw [pullbackMetricCoefficients_roundShellCover D (hp hK)] at he
  rw [fderiv_pullbackMetricCoefficients_roundShellCover D (hp hK)] at hde
  exact ⟨by simpa only [dist_eq_norm,norm_sub_rev] using he,by
    simpa only [dist_zero_right,dist_zero_left] using hde⟩

end DifferentialGeometry.FourManifold
