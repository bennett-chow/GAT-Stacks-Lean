/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.CoreCover
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.Alternatives

/-! Finite resolution of all terminal cores, with the selected descendants in their own units. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- A selected, labeled body ball with the metric in its current unit of observation. -/
structure LabeledBodyBall (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] (δ : ℝ) where
  metric : SmoothRiemannianMetric (𝓡 4) M
  complete : RiemannianMetricComplete metric
  center : M
  index : ℕ
  model : RoundSphereQuotient.{0,0} E 3
  label : IsLabeledBodyCenter metric complete δ center index model

namespace LabeledBodyBall
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] {δ : ℝ}

/-- The child metrics are the stated rescaling of the parent. All children in each selected
patch have smaller order and satisfy the given continuation P. -/
def HasResolvedPatch (A : LabeledBodyBall M δ) (b : ℝ) (hb : 0 < b) (q : M)
    (r₀ : ℝ) (N : ℕ) (P : LabeledBodyBall M δ → Prop) : Prop :=
  ∃ m ≤ N, ∃ B : Fin m → LabeledBodyBall M δ,
    Function.Injective (fun a => (B a).center) ∧
    (∀ a, (B a).metric = scaleMetric (b⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hb)) A.metric ∧
      (B a).center ∈ riemannianBallOf A.metric q (2*b) ∧
      r₀ < dyadicRadius (B a).index ∧ Nat.card (B a).model.Γ < Nat.card A.model.Γ ∧ P (B a)) ∧
    ∀ z ∈ riemannianBallOf A.metric q b,
      (∀ a, z ∉ riemannianBallOf A.metric (B a).center (b*dyadicRadius (B a).index)) →
      ENNReal.ofReal (b*r₀) < harmonicRadius A.metric z

/-- One nonterminal generation covers the closed core and retains the same finite
families of smaller balls for the continuations. -/
def HasResolvedCore (A : LabeledBodyBall M δ) (r₀ : ℝ) (N K : ℕ)
    (P : LabeledBodyBall M δ → Prop) : Prop :=
  ∃ β, IsGreatest {l : ℕ | Real.log (Nat.card A.model.Γ) - δ ≤
      logVolumeRatio A.metric δ A.center (dyadicRadius l / 4)} β ∧
    ∃ S : Finset M, S.card ≤ K ∧
      (S : Set M) ⊆ riemannianClosedBallOf A.metric A.center (dyadicRadius β) ∧
      (∀ z ∈ riemannianClosedBallOf A.metric A.center (dyadicRadius β),
        ∃ q ∈ S, z ∈ riemannianBallOf A.metric q (dyadicRadius β / 16)) ∧
      ∀ q ∈ S, A.HasResolvedPatch (dyadicRadius β / 16) (div_pos (dyadicRadius_pos β) (by norm_num))
        q r₀ N P

/-- At depth zero a regular leaf is required. Each further level can instead resolve an
entire terminal core, with at most K patches of at most N selected children. -/
def HasFiniteCoreResolution (r r₀ : ℝ) (N K : ℕ) : ℕ → LabeledBodyBall M δ → Prop
  | 0, A => Nat.card A.model.Γ = 1 ∧
      ∀ y ∈ riemannianClosedBallOf A.metric A.center (dyadicRadius A.index),
        HasEllipticChart A.metric (1/2) 2 y (r*dyadicRadius A.index)
  | d+1, A => (Nat.card A.model.Γ = 1 ∧
      ∀ y ∈ riemannianClosedBallOf A.metric A.center (dyadicRadius A.index),
        HasEllipticChart A.metric (1/2) 2 y (r*dyadicRadius A.index)) ∨
      A.HasResolvedCore r₀ N K (HasFiniteCoreResolution r r₀ N K d)
end LabeledBodyBall

/-- All the original terminal cores resolve in finitely many generations. A root group of
order m needs at most m−1 refinements, with uniform relative radii, counts and leaf charts. -/
theorem exists_finite_terminal_core_resolutions {v : ℝ} (hv : 0 < v) :
    ∃ τ r : ℝ, 0 < τ ∧ 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ ≤ τ →
      ∃ (r₀ : ℝ) (N K : ℕ), 0 < r₀ ∧
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (A : LabeledBodyBall M δ),
      (∀ z, Real.sqrt (normSq0S A.metric z 2 (metricRicciAt A.metric z)) ≤ 3*δ) →
      HasFourVolumeLowerBound A.metric v →
      LabeledBodyBall.HasFiniteCoreResolution r r₀ N K (Nat.card A.model.Γ - 1) A := by
  obtain ⟨t,r,ht,hr,Hleaf⟩ := exists_labeled_body_alternative
  refine ⟨min t 1,r,lt_min ht zero_lt_one,hr,?_⟩
  intro δ hδ hδt
  have hδ₁ := hδt.trans (min_le_right ..)
  obtain ⟨r₀,N,K,hr₀,Hcore⟩ := exists_terminal_core_refinement hv hδ hδ₁
  refine ⟨r₀,N,K,hr₀,?_⟩
  intro M _ _ _ _ _ _ _
  have resolve (d : ℕ) (A : LabeledBodyBall M δ) (hord : Nat.card A.model.Γ ≤ d+1)
      (hRic : ∀ z, Real.sqrt (normSq0S A.metric z 2 (metricRicciAt A.metric z)) ≤ 3*δ)
      (hvol : HasFourVolumeLowerBound A.metric v) :
      LabeledBodyBall.HasFiniteCoreResolution r r₀ N K d A := by
    induction d generalizing A with
    | zero =>
      rcases Hleaf M A.metric A.complete A.center A.index A.model δ hδ
        (hδt.trans (min_le_left ..)) hRic A.label with h | h
      · exact h
      · omega
    | succ d ih =>
      rcases Hleaf M A.metric A.complete A.center A.index A.model δ hδ
        (hδt.trans (min_le_left ..)) hRic A.label with h | ⟨_,β,hβ⟩
      · exact Or.inl h
      apply Or.inr
      obtain ⟨S,hS,hsub,hcov,H⟩ := Hcore M A.metric A.complete hRic hvol A.center A.index β
        A.model A.label hβ
      refine ⟨β,hβ,S,hS,hsub,hcov,?_⟩
      intro q hq
      let b := dyadicRadius β / 16
      have hb : 0 < b := div_pos (dyadicRadius_pos β) (by norm_num)
      have hb₁ : b ≤ 1 := by
        have h := show dyadicRadius β ≤ 1 from dyadicRadius_antitone (Nat.zero_le β)
        dsimp [b]; linarith
      let G := scaleMetric (b⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hb)) A.metric
      have hG : RiemannianMetricComplete G := A.complete.scaleMetric _ _
      have hRic' z : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ 3*δ := by
        rw [metricRicci_norm_scale, inv_pow, inv_inv]
        exact (mul_le_mul_of_nonneg_left (hRic z) (sq_nonneg b)).trans
          (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hb.le hb₁))
      obtain ⟨m,hm,y,j,D,hinj,hchildren,houtside⟩ := H q hq
      let B (a : Fin m) : LabeledBodyBall M δ := ⟨G,hG,y a,j a,D a,(hchildren a).2.2.2⟩
      refine ⟨m,hm,B,hinj,?_,houtside⟩
      intro a
      obtain ⟨hnear,hrad,hless,_⟩ := hchildren a
      have ho : Nat.card (B a).model.Γ ≤ d+1 := by change Nat.card (D a).Γ ≤ d+1; omega
      exact ⟨rfl,hnear,lt_of_mul_lt_mul_left hrad hb.le,hless,
        ih (B a) ho hRic' (hvol.blowup hb hb₁)⟩
  intro A hRic hvol
  exact resolve _ A (by have := Nat.card_pos (α := A.model.Γ); omega) hRic hvol
end DifferentialGeometry.FourManifold
