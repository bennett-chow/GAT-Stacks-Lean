/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellVolume.Original
import RicciFlow.CheegerNaber2015.FourManifold.RadialDistance.Native
import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.Catalogue

/-! One finite list of models with simultaneous marked distances, first metric jets and volumes. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Metric.SplitCone DifferentialGeometry.Geometry
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "E" => Coordinates 4

/-- A finite spherical space-form catalogue depends only on the original unit-volume
bound. Every sufficiently pinched original manifold has one listed model giving its
marked closed two-ball, the Cartesian metric and first derivatives on the selected radial
shell, its unit-ball volume and its normalized logarithmic ratio. The independent upper
bounds for the curvature parameter and the variation of the volume ratio permit rescaling. -/
theorem exists_finite_round_shell_models_of_fixed_window {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0,0} E 3),
      (∀ Q ∈ models, (Nat.card Q.Γ : ℝ)*v ≤ euclideanUnitBallVolume 4) ∧
      ∀ {a u ε : ℝ}, 0 < a → a ≤ u → u < 4 → 0 < ε →
      ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M]
      [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g)
      (p : M) (κ : ℝ), 0 ≤ κ → κ ≤ δ →
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3*κ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      |logVolumeRatio g κ p 4 - logVolumeRatio g κ p (1/4)| ≤ δ →
      ∃ Q ∈ models, HasRoundQuotientApproximation g hg p Q 2 ε ∧
        (∃ e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞,
          IsMarkedC1RoundShellApproximation Q g p a u ε e) ∧
        |logVolumeRatio g κ p 1 - Real.log (Nat.card Q.Γ)| < ε ∧
        |(riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) -
          euclideanUnitBallVolume 4 / (Nat.card Q.Γ : ℝ)| < ε := by
  classical
  obtain ⟨models,hm,hcover⟩ := exists_finite_round_links_of_group_order hv
  refine ⟨models,hm,?_⟩
  intro a u ε ha hau hu hε
  by_contra! hbad
  let d (i : ℕ) := 1/((i:ℝ)+1)
  have hd i : 0 < d i := by dsimp [d]; positivity
  have hd₁ i : d i ≤ 1 := by
    dsimp [d]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hd₀ : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose M top ch sm sep sepT sig conn g hg p κ hκ hκ' hRic hvol hdrop hfail using
    fun i => hbad (d i) (hd i) (hd₁ i)
  let : ∀ i, TopologicalSpace (M i) := top
  let : ∀ i, ChartedSpace E (M i) := ch
  let : ∀ i, IsManifold (𝓡 4) ∞ (M i) := sm
  let : ∀ i, T2Space (M i) := sep
  let : ∀ i, T2Space (TangentBundle (𝓡 4) (M i)) := sepT
  let : ∀ i, SigmaCompactSpace (M i) := sig
  let : ∀ i, ConnectedSpace (M i) := conn
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  have hκ₀ := squeeze_zero hκ hκ' hd₀
  have hpin : Tendsto (fun i => logVolumeRatio (g i) (κ i) (p i) 4 -
      logVolumeRatio (g i) (κ i) (p i) (1/4)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => by simpa only [Real.norm_eq_abs] using hdrop i) hd₀
  have hlow : ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(1 ^ 2))) := by
    apply Eventually.of_forall
    intro i
    simpa using ricciBoundedBelow_of_metricRicci_norm_le (g i) 3
      (fun z => by linarith [hRic i z,hκ' i,hd₁ i])
  obtain ⟨φ,hφ,Y,dY,pr,b,H⟩ := exists_pointed_limit_of_eventual_ricci_lower M g hg p
    (q := 1) zero_le_one hlow
  obtain ⟨τ,hτ,⟨C⟩⟩ := H.exists_expandingPointedComparisons
  let f := φ ∘ τ
  have hf : StrictMono f := hφ.comp hτ
  obtain ⟨R⟩ := nonempty_roundRadialModel_of_fixed_window (fun i => g (f i)) (fun i => hg _)
    (fun i => p (f i)) (fun i => hκ _) (hκ₀.comp hf.tendsto_atTop) (fun i => hRic _) hv
    (fun i => hvol _) (hpin.comp hf.tendsto_atTop) b C.toPointed
  obtain ⟨ho,_⟩ := exists_measured_roundShell_subsequence_of_fixed_window
    (fun i => g (f i)) (fun i => hg _) (fun i => p (f i)) (fun i => hκ _)
    (hκ₀.comp hf.tendsto_atTop) (fun i => hRic _) hv (fun i => hvol _)
    (hpin.comp hf.tendsto_atTop) b R ha hau hu C
  obtain ⟨D,hD,A,hA⟩ := hcover R.quotient ho
  let := R.region.linkAtlas
  let := R.region.linkManifold
  let S : RoundRadialModel b := ⟨R.region,D,R.angular.trans A,by
    rw [← Diffeomorph.pullbackMetricCross_trans,hA,R.angularMetric]⟩
  obtain ⟨_,σ,hσ,e,he,hV,hℓ⟩ := exists_measured_roundShell_subsequence_of_fixed_window
    (fun i => g (f i)) (fun i => hg _) (fun i => p (f i)) (fun i => hκ _)
    (hκ₀.comp hf.tendsto_atTop) (fun i => hRic _) hv (fun i => hvol _)
    (hpin.comp hf.tendsto_atTop) b S ha hau hu C
  have hdist := S.eventually_roundQuotientApproximation_two
    (fun i => g (f i)) (fun i => hg _) (fun i => p (f i)) hε C.toPointed
  obtain ⟨i,hi,hc,hl,hv'⟩ := ((hσ.tendsto_atTop.eventually hdist).and
    ((he ε hε).and (((Metric.tendsto_nhds.mp hℓ) ε hε).and
      ((Metric.tendsto_nhds.mp hV) ε hε)))).exists
  exact (hfail (f (σ i)) D hD hi ⟨e i,hc⟩ (by simpa [Real.dist_eq] using hl)).not_gt
    (by simpa [Real.dist_eq] using hv')

end DifferentialGeometry.FourManifold
