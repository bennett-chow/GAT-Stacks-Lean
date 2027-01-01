/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSliceBudget
import OriginalRowPriceSources

/-! # Absorb the three losses on a physical slice -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open Tensor0SBundle

local notation "Met" => SmoothRiemannianMetric II M

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- After choosing the profiles fix K and the tolerance once. The
estimate works for all physical trials with this tolerance. -/
def nativeAbsorbedSliceContract : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℝ, 8 ≤ R → ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ,
    ∀ H P : ℝ, 0 ≤ H → 0 ≤ P → ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
    ∀ (g : Met), CanonicalKahler.Hermitian g →
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
    let μ := riemannianVolumeMeasure II M g
    ∀ (ρ : Sc) (k : Lp ℝ 2 μ), (∀ x, 0 < ρ x) → ⇑ρ =ᵐ[μ] k →
    let ν := nativeRowMeasure μ k
    IsProbabilityMeasure ν →
    ∀ (u v : Sc) (q w : ℝ), 0 < q → (∀ x, normGradSqFun g u x ≤ 1) →
    ∀ (Y χ θ τ : Sc) (A b D : ℝ) (F : M → ℝ),
      let X := fun x => (u x - w) / Real.sqrt q
      let Z := fun x => v x / Real.sqrt q
      let V := gradG g u
      let J := nativeQuarterTurn V
      let W := H + L + 6
      let U := fun x => Y x / Real.sqrt q - X x - (A - L)
      let e := fun x => Real.sqrt (nativeProfileEnergy g ρ u v q w x + q * normGradSqFun g χ x)
      let G := fun x => Real.sqrt (1 + e x ^ 2 +
        q * normGradSqFun g (fun y => Real.log (ρ y)) x +
        q * normGradSqFun g θ x + q * normGradSqFun g τ x)
      let Q := {x | |X x| ≤ 4 ∧ |Z x| ≤ 4}
      let I := Q.indicator (fun _ => (1 : ℝ))
      let T := fun x => nativeProfileMajorant L R c C A (X x) (F x) (χ x) (θ x) (τ x) (I x)
      A ∈ Icc (L : ℝ) H → |b| ≤ 1 → (∀ x, F x ∈ Icc 0 A) →
      HasCompactSupport χ → (∀ x, χ x ∈ Icc 0 1) →
      (∀ x ∉ tsupport (χ : M → ℝ), χ x = 0 ∧ mvfderiv II χ x = 0) →
      (∀ x, θ x ∈ Icc 0 1) → (∀ x, τ x ∈ Icc 0 (2 * K)) →
      (∫ x, 1 - χ x ∂ν) ≤ δ → (∫ x, 1 - θ x ∂ν) ≤ P / (2 * K) →
      Integrable (fun x => e x * G x) ν → (∫ x, e x * G x ∂ν) ≤ δ →
      (∀ x ∈ tsupport (χ : M → ℝ), |Y x / Real.sqrt q - F x| ≤ 1) →
      (∀ x ∈ tsupport (χ : M → ℝ), |U x| ≤ W →
        let m := g.inner x (V x) (V x)
        θ x * (mvfderiv II Y x (V x) - m) + U x * nativeScaledAction V (Real.sqrt q) θ x ≤
          (1 - m) / 2 - θ x * (b * q * ricciBilinear g x (V x) (V x)) -
            q * (hessFun g τ x (V x) (V x) + hessFun g τ x (J x) (J x)) / 4 +
            3 * W ^ 2 / (4 * K)) →
      ((A - L) * ((∫ x, 1 - χ x ∂ν) + (∫ x, 1 - θ x ∂ν)) ≤ 2 →
        Integrable T ν ∧ (∫ x, T x ∂ν) ≤
          C * (3 * (6 + D + P) + 1) + c * (2 * P + 1) * ((L : ℝ) + 1) / R + 1 - (A - L) / 4) →
      (A - L) / 4 ≤ C * (3 * (6 + D + P) + 1) + 3 +
        c * (2 * P + 1) * ((L : ℝ) + 1) / R

private lemma square_indicator {Ω : Type*} (s : Set Ω) (x : Ω) :
    let Q := s.indicator (fun _ => (1 : ℝ)) x
    Q ∈ Icc 0 1 ∧ (Q ≠ 0 → x ∈ s) := by
  intro Q
  by_cases hx : x ∈ s
  · have h : Q = 1 := Set.indicator_of_mem hx _
    exact ⟨⟨zero_le_one.trans h.ge, h.le⟩, fun _ => hx⟩
  have h : Q = 0 := Set.indicator_of_notMem hx _
  exact ⟨⟨h.ge, h.trans_le zero_le_one⟩, fun h' => (h' h).elim⟩

private lemma move_loss {x y z r s : ℝ} (h : x ≤ y - z - r + s) :
    x ≤ y + s - z - r := by linarith only [h]

/-- All constants outside the vanishing errors retain the order of
the plane construction. No derivative constant enters the final price. -/
theorem native_absorbed_slice : nativeAbsorbedSliceContract (E := E) (M := M) := by
  obtain ⟨c, hc, hr⟩ := native_priced_profiles
  refine ⟨c, hc, ?_⟩
  intro R hR
  obtain ⟨C, hC, hl⟩ := hr R hR
  refine ⟨C, hC, ?_⟩
  intro L H P hH hP
  obtain ⟨f, h, hf, hh, hfc, hhc, hf0, hh0, hprice⟩ := hl L
  obtain ⟨C₀, hc₀, hcomp⟩ :=
    native_integrated_profile (E := E) (M := M) f h hf hh hfc hhc hf0 hh0
  obtain ⟨K, M₀, δ, hK, h₁, h₂, h₃, h₄, hδ, hloss, hprod, hmass⟩ :=
    native_slice_budget C₀ H P (H + L + 6) (Real.sqrt (2 * ((Module.finrank ℝ E : ℝ) + 1)))
      hc₀ hH hP (by positivity)
  refine ⟨K, δ, hK, hδ, ?_⟩
  intro g hg hclosed μ ρ k hp hk ν hν u v q w hq hu Y χ θ τ A b D F
    X Z V J W U e G Q I T hA hb hF hχ hχ' hχ0 hθ hτ hdχ hdθ hi hd hy hs ht
  have ha : A - L ∈ Icc 0 H :=
    ⟨sub_nonneg.mpr hA.1, (sub_le_self _ (Nat.cast_nonneg _)).trans hA.2⟩
  obtain ⟨hiT, huT⟩ := ht (hmass _ _ _ ha hdχ hdθ)
  have hf' (x : M) := hprice (X x) (Z x) A (F x) (Y x / Real.sqrt q) hA.1 (hF x)
  have hlo : 0 ≤ 3 * W ^ 2 / (4 * K) := by positivity
  have hbound := hcomp g hg hclosed ρ k hp hk hν u v q w hq hu Y χ θ τ
    (A - L) b M₀ (3 * W ^ 2 / (4 * K)) δ T h₁ h₂ hlo hb hχ hχ' hχ0
    (fun x => (abs_of_nonneg (hθ x).1).trans_le (hθ x).2)
    (fun x => (abs_of_nonneg (hτ x).1).trans_le ((hτ x).2.trans h₄)) hi hd
  have hh' : 0 ≤ C₀ * (3 * W ^ 2 / (4 * K)) + (∫ x, T x ∂ν) + 12 * M₀ ^ 2 * δ := by
    refine hbound ?_ hiT ?_
    · intro x hx hfne
      have hW : |U x| ≤ W := ((hf' x).1 hfne (hy x hx)).trans
        (add_le_add (add_le_add hA.2 le_rfl) le_rfl)
      exact ⟨hW.trans h₃, move_loss (hs x hx hW)⟩
    · apply ae_of_all
      intro x
      obtain ⟨hI, hI'⟩ := square_indicator Q x
      apply (hf' x).2 (χ x) (θ x) (τ x) (I x) (hχ' x) (hθ x) (hτ x).1 _ hI hI'
      intro hx
      exact hy x (Classical.byContradiction fun h0 => hx (hχ0 x h0).1)
  unfold W at hh'
  linarith only [hh', hloss, huT, hprod]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_absorbed_slice))

end DifferentialGeometry.PDE.RicciFlow
end
