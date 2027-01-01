/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindowModel.Tolerance
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindowRadius.Original
import RicciFlow.CheegerNaber2015.FourManifold.FixedEnds.Original
import RicciFlow.CheegerNaber2015.FourManifold.BoundedQuotient.Uniqueness

/-! The original annular regularity theorem with one quotient and both printed conclusions. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Metric.SplitCone DifferentialGeometry.Geometry
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "V" => Coordinates 4

/-- Theorem 8.6 with one quotient selected on the original manifold. The radius
constant, finite catalogue and marked uniqueness tolerance depend only on noncollapse.
The diffeomorphism has its exact open domain and the sum of both Cartesian suprema.
The same model recovers the measured density and is unique up to orthogonal conjugacy
among all bounded-order spherical quotients passing the marked two-ball test. -/
theorem fixed_window_annular_regularity {v : ℝ} (hv : 0 < v) :
    ∃ (models : Finset (RoundSphereQuotient.{0,0} V 3)) (r θ : ℝ),
      0 < r ∧ 0 < θ ∧ (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * v ≤ euclideanUnitBallVolume 4) ∧
      ∀ ε > (0:ℝ), ε < 2 → ∃ δ₀ > (0:ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      |logVolumeRatio g δ p 4 - logVolumeRatio g δ p (1 / 4)| < δ →
      let d := fun y => (riemannianEDistOf g y p).toReal
      (∀ x : M, ε ≤ d x → d x ≤ 2 → ENNReal.ofReal (r*ε) < harmonicRadius g x) ∧
      ∃ Q ∈ models, HasRoundQuotientApproximation g hg p Q 2 (min θ ε) ∧
        (∀ D : RoundSphereQuotient.{0,0} V 3, Nat.card D.Γ ≤ ⌈euclideanUnitBallVolume 4 / v⌉₊ →
          HasRoundQuotientApproximation g hg p D 2 θ →
          ∃ U : V ≃ₗᵢ[ℝ] V, Q.ρ.range.map (MulAut.conj U).toMonoidHom = D.ρ.range) ∧
        |logVolumeRatio g δ p 1 - Real.log (Nat.card Q.Γ)| < ε ∧
        |(riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) -
          euclideanUnitBallVolume 4 / (Nat.card Q.Γ : ℝ)| < ε ∧
        ∃ e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞,
          e.source = (fun z => z.1.val) ⁻¹' Ioo ε 2 ∧ d ⁻¹' Ioo ε 2 ⊆ e.target ∧
          e.target ⊆ d ⁻¹' Ioo (ε/2) (2+ε) ∧ annulusCartesianMetricError
            (pullbackMetricCoefficients g (e ∘ roundShellCover Q)) ε 2 < ε := by
  obtain ⟨models,hm,HM⟩ := exists_finite_round_shell_models_of_fixed_window hv
  obtain ⟨r,hr,HR⟩ := exists_linear_harmonicRadius_of_fixed_window hv
  let N := ⌈euclideanUnitBallVolume 4 / v⌉₊
  have hN (Q) (hQ : Q ∈ models) : Nat.card Q.Γ ≤ N := by
    have h := (le_div_iff₀ hv).mpr (hm Q hQ)
    exact_mod_cast h.trans (Nat.le_ceil _)
  obtain ⟨θ,hθ,HU⟩ := exists_unique_marked_quotient_of_bounded_order N
  refine ⟨models,r,θ,hr,hθ,hm,?_⟩
  intro ε hε hε₂
  obtain ⟨t,u,γ,ht,htε,h₂u,hu,hγ,H⟩ :=
    exists_exact_shell_of_marked_charts hε hε₂ (by norm_num) (half_pos hε) hε
  let η := min γ (min θ ε)
  have hη : 0 < η := lt_min hγ (lt_min hθ hε)
  have hηε : η ≤ ε := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨d₁,hd₁,_hd₁',HD⟩ := HM ht ((htε.trans hε₂).trans h₂u).le hu hη
  obtain ⟨d₂,hd₂,HR'⟩ := HR ε hε
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,?_⟩
  intro δ hδ hδ' M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol hpin d
  have hδ₁ := hδ'.trans (min_le_left ..)
  have hδ₂ := hδ'.trans (min_le_right ..)
  obtain ⟨Q,hQ,hgh,⟨e,he⟩,hlog,hmeas⟩ := HD M g hg p δ hδ.le hδ₁ hRic hvol
    (hpin.le.trans hδ₁)
  obtain ⟨f,hs,hin,hout,hjet⟩ := H M g p Q e (he.mono (min_le_left ..))
  refine ⟨HR' δ hδ hδ₂ M g hg p hRic hvol hpin,Q,hQ,hgh.mono (min_le_right ..),
    fun D hD => HU M g hg p Q D (hN Q hQ) hD (hgh.mono ((min_le_right ..).trans (min_le_left ..))),
    hlog.trans_le hηε,hmeas.trans_le hηε,f,hs,hin,fun y hy => ?_,hjet⟩
  obtain ⟨h₁,h₂⟩ := hout hy
  change ε/2 < (riemannianEDistOf g y p).toReal ∧ (riemannianEDistOf g y p).toReal < 2+ε
  constructor <;> linarith

end DifferentialGeometry.FourManifold
