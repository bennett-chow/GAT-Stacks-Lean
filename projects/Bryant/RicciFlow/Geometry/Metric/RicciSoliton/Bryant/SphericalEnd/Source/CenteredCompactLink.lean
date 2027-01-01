/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenteredLevelRows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ImmersedLevelCurvature
import RicciFlow.Geometry.Metric.Convergence.CompactReferenceInjectivity
import RicciFlow.Geometry.Metric.MapDistance

/-! # A fixed compact limit link of physical spheres on a nearby tangent row -/

noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open BryantLaw SphericalEnd
local notation "I₄" => 𝓡 4
local notation "I₃" => 𝓡 3
local notation "J" => ModelWithCorners.prod I₃ 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private local instance : NeZero (Module.finrank ℝ (Euc 3)) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

private theorem exists_reference_radius (G : SmoothRiemannianMetric I₃ RoundLink) (α : RoundLink) :
    ∃ R : ℝ, 0 < R ∧ ∀ β, ENNReal.ofReal (Real.sqrt 4) * riemannianEDistOf G α β ≤
      ENNReal.ofReal R := by
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMaxOn ⟨α, mem_univ _⟩
    (Geometry.Riemannian.continuous_riemannianEDist G α).continuousOn
  let d := riemannianEDistOf G α q
  let R := Real.sqrt 4 * d.toReal + 1
  refine ⟨R, by dsimp only [R]; positivity, fun β => ?_⟩
  have hd : d ≠ ⊤ := riemannianEDistOf_ne_top G α q
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt 4) * d := mul_le_mul' le_rfl (hq (mem_univ β))
    _ = ENNReal.ofReal (Real.sqrt 4 * d.toReal) := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_toReal hd]
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by dsimp [R]; linarith)

/-- One spatial radius, depending only on the compact reference sphere and its
mark, suffices for smooth compactness of every row of centered physical levels.
The resulting markings of the original levels keep their specified marks. -/
theorem exists_centered_compact_link_radius (G : SmoothRiemannianMetric I₃ RoundLink)
    (α : RoundLink) :
    ∃ R : ℝ, 0 < R ∧ ∀ (_H : SmoothCylindricalModel g f)
      (x : ℕ → M) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n), Tendsto d atTop (𝓝 0) →
      ∀ p δ, (∀ᶠ n in atTop, HasCenteredLevelAtScale (g := g) (f := f) (x n) α (d n)
        (hd n) G p δ) →
      (∀ j : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop,
        let Gₙ := scaleMetric (d n^2) (sq_pos_of_pos (hd n)) g
        ∀ y ∈ riemannianClosedBallOf Gₙ (x n) R, curvDerivNorm j Gₙ y ≤ C) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (Ψ : ℕ → PartialDiffeomorph J I₄ RoundCylinder M ∞)
        (h : ℕ → RoundLink → ℝ)
        (hr : ∀ n, IsRegularSphericalLevelGraph g f (Ψ n) (f (x (σ n))) (h n)),
        (∀ n, Ψ n (α,h n α) = x (σ n)) ∧
        (∀ n β, Ψ n (β,h n β) ∈ riemannianClosedBallOf
          (scaleMetric (d (σ n)^2) (sq_pos_of_pos (hd _)) g) (x (σ n)) R) ∧
        ∃ q : SmoothRiemannianMetric I₃ RoundLink, ∃ Φ : ℕ → (RoundLink ≃ₘ⟮I₃,I₃⟯ RoundLink),
          (∀ n, Φ n α = α) ∧ MetricCInfConvergenceOnCompacts
            (fun n => Diffeomorph.pullbackMetricCross
              (markedGraphMetric g f (Ψ n) (hr n) (d (σ n)) (hd _)) (Φ n)) q q := by
  classical
  obtain ⟨R, hR, hdist⟩ := exists_reference_radius G α
  refine ⟨R, hR, ?_⟩
  intro H x d hd hzero p δ hlevel hamb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlevel
  let τ (n : ℕ) := n+N
  have hτ : StrictMono τ := fun _ _ hn => Nat.add_lt_add_right hn N
  have hlev (n : ℕ) := hN (τ n) (Nat.le_add_left N n)
  choose Ψ h hr hmark hquad hclose using hlev
  let F (n : ℕ) (β : RoundLink) := Ψ n (β, h n β)
  let L n := markedGraphMetric g f (Ψ n) (hr n) 1 zero_lt_one
  let B n := markedGraphMetric g f (Ψ n) (hr n) (d (τ n)) (hd _)
  let m n := scaleMetric (d (τ n) ^ 2) (sq_pos_of_pos (hd _)) g
  have hF (n : ℕ) : ContMDiff I₃ I₄ ∞ (F n) := (hr n).2.2.1.isImmersion.contMDiff
  have hI (n : ℕ) : IsPotentialLevelImmersion g f (L n) (F n) := by
    refine ⟨hF n, fun β v w => ?_, ⟨_, funext fun β => (hr n).2.2.2.1 β⟩⟩
    simp only [L, F, markedGraphMetric, SmoothRiemannianMetric.pullbackOfImmersion_inner,
      scaleMetric_inner, one_pow, one_mul]
  have hB (n : ℕ) : B n = scaleMetric (d (τ n)^2) (sq_pos_of_pos (hd _)) (L n) := by
    ext β v w
    simp only [B, L, markedGraphMetric, SmoothRiemannianMetric.pullbackOfImmersion_inner,
      scaleMetric_inner, one_pow, one_mul]
  have hrange (n : ℕ) (β : RoundLink) : F n β ∈ riemannianClosedBallOf (m n) (x (τ n)) R := by
    change riemannianEDistOf (m n) (x (τ n)) (F n β) ≤ _
    rw [← hmark n]
    have hmap := RicciFlow.Geometry.Metric.riemannianEDistOf_map_le_of_inner_le
      (B n) (m n) ((hF n).of_le (by simp)) (fun v w => le_of_eq (by
        simp only [hB, m, scaleMetric_inner, (hI n).inner])) α β
    exact hmap.trans ((edistOf_le_of_quad G (B n) (by norm_num : 0 < (4 : ℝ))
      (fun z v => (hquad n z v).2) α β).trans (hdist β))
  obtain ⟨E, hE, henergy⟩ := H.exists_positive_hamiltonEnergy
  have hj := uniform_curvature_of_scaled_potential_levels H.steady hE henergy hI
    (d ∘ τ) (fun n => hd _) (hzero.comp hτ.tendsto_atTop) (fun j => by
      obtain ⟨C, hC⟩ := hamb j
      exact ⟨C, (hτ.tendsto_atTop.eventually hC).mono fun n hn β => hn _ (hrange n β)⟩)
  obtain ⟨σ, hσ, Q, Φ, hfix, hcon⟩ := exists_global_gauge_of_compact_reference G B α
    (.of_forall hquad) (fun j => by
      obtain ⟨C, hc⟩ := hj j
      refine ⟨max C 0, le_max_right .., hc.mono fun n hn β => ?_⟩
      rw [hB]
      exact (hn β).trans (le_max_left ..))
  exact ⟨τ ∘ σ, hτ.comp hσ, Ψ ∘ σ, h ∘ σ, fun n => hr _, fun n => hmark _,
    fun n => hrange _, Q, Φ, hfix, hcon⟩

/-- A single choice of reference radius, made before choosing a sequence of levels
or a nearby tangent row. -/
noncomputable def centeredCompactLinkRadius (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) (G : SmoothRiemannianMetric I₃ RoundLink) (α : RoundLink) : ℝ :=
  (exists_centered_compact_link_radius (g := g) (f := f) G α).choose

theorem centeredCompactLinkRadius_pos (G : SmoothRiemannianMetric I₃ RoundLink) (α : RoundLink) :
    0 < centeredCompactLinkRadius g f G α :=
  (exists_centered_compact_link_radius (g := g) (f := f) G α).choose_spec.1

end BryantBlueprint.SmoothCylindricalModel
