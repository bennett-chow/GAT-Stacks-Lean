/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the actual measure with a Cartier frame.
-/
import CurveRatio
import MeasureCurvature
import HermitianVolume
import HermitianSlope

/-! # The one-slice comparison on a dense open of regular points

The frame test must be supplied by the geometric identification of the
measure. The scalar equation at one time fixes a positive density ratio.
The curvature equation is separate.
-/

noncomputable section
open Set Filter Manifold ComplexManifold MeasureTheory
open AlgebraicGeometry CategoryTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck.OneSlice

/-- Field denominators cancel before the stalk equality is evaluated. -/
theorem sameFrameJet {A K : Type*} [CommRing A] [Field K]
    (ι : A →+* K) (hi : Function.Injective ι) (ε : A →+* ℂ)
    (ℓ : ℕ) (d P : K) (at' ab ut ub : A) (J : ℂ)
    (ht : ι at' ≠ 0) (hb : ι ab ≠ 0)
    (hut : ι ut = (ι at' * P)⁻¹ ^ ℓ / d)
    (hub : ι ub = (ι ab * P)⁻¹ ^ ℓ / d) :
    ε ut * (ε at' * J) ^ ℓ = ε ub * (ε ab * J) ^ ℓ := by
  have cancel (a u : A) (ha : ι a ≠ 0)
      (hu : ι u = (ι a * P)⁻¹ ^ ℓ / d) :
      ι (u * a ^ ℓ) = P⁻¹ ^ ℓ / d := by
    rw [map_mul, map_pow, hu, div_mul_eq_mul_div, ← mul_pow,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  have he : ut * at' ^ ℓ = ub * ab ^ ℓ :=
    hi ((cancel at' ut ht hut).trans (cancel ab ub hb hub).symm)
  have hev := congrArg ε he
  simp only [map_mul, map_pow] at hev
  rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, hev]

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- The physical germ and its central coefficient on just D, using
one fixed index j of a cover indexed by scheme points. -/
def DenseFrameTest (r : V → (Sℂ ⟶ X))
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : X → X.Opens)
    (d : X → X.functionField) (H : X → (Sℂ ⟶ X) → ℝ) (C : ℝ)
    (ν : Measure V) (D : Set V) (j : X) : Prop :=
  ∀ v ∈ D, r v (IsLocalRing.closedPoint ℂ) ∈ U j ∧
    ∃ (c : KltChart r E v) (u : X.presheaf.stalk (r v (IsLocalRing.closedPoint ℂ)))
      (P : F → ℝ),
      algebraMap _ X.functionField u = rationalCoefficient c Q ℓ (d j) ∧
      ContDiffAt ℝ ∞ P (chartAt F v v) ∧
      HasVolumeGerm ν E v (Real.exp ∘ P) ∧
      let J := ((Pi.basisFun ℂ Iₙ).det.compLinearMap
        (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ v : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E
      Real.exp (P (chartAt F v v)) =
        C * (‖nativeDiscPointEvaluation (r v) u * J ^ ℓ‖ ^ 2 /
          H j (r v)) ^ (1 / (ℓ : ℝ))

variable [T2Space V] [SigmaCompactSpace V]
    {r : V → (Sℂ ⟶ X)}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} {ℓ : ℕ}
    {U : X → X.Opens} {d : X → X.functionField} {H : X → (Sℂ ⟶ X) → ℝ}
    {C : ℝ} {ν : Measure V} {D : Set V} {j : X}
    {R S : V → ℝ} {h : SmoothRiemannianMetric 𝓘(ℝ, F) V}

/-- Compare two continuous ratios over the identical reference metric. -/
theorem identify (hR : IsKltRatio r Q E ℓ U d H C h R) (hc : Continuous R)
    (hs : Continuous S) (hp : ∀ v, 0 < S v) (hν : ν = adaptedVolume h S)
    (hd : Dense D) (ht : DenseFrameTest r Q E ℓ U d H C ν D j) :
    ν = adaptedVolume h R := by
  have hEq : S = R := by
    apply Continuous.ext_on hd hs hc
    intro v hv
    obtain ⟨hj, c, u, P, hu, hP, hg, hval⟩ := ht v hv
    rw [hν] at hg
    have he := (log_density_germ E h hs v P hP hg).self_of_nhds
    change P (chartAt F v v) = Real.log (adaptedDensity E h S v (chartAt F v v)) at he
    rw [adapted_density_center] at he
    have hk := klt_coefficient_pos E h v
    have hu' := ((hR v).2.2 c j hj).2 u hu
    apply mul_right_cancel₀ hk.ne'
    calc
      S v * kltCoefficient E h v = Real.exp (P (chartAt F v v)) := by
        rw [he, Real.exp_log (mul_pos (hp v) hk)]
      _ = R v * kltCoefficient E h v := Eq.trans hval hu'
  rw [hν, hEq]

/-- The scalar input is needed only at τ for the volume comparison. -/
theorem oneSlice (g : ℝ → SmoothRiemannianMetric II V)
    (φ : ℝ → V → ℝ) {T τ : ℝ} (hτ : τ ∈ Ioo 0 T)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun a : ℝ × V => φ a.1 a.2) (Ioo 0 T ×ˢ univ))
    (he : kahlerVolume (g τ) = ν.withDensity
      (fun v => ENNReal.ofReal (Real.exp (deriv (fun s => φ s v) τ / 2))))
    (hR : IsKltRatio r Q E ℓ U d H C (g τ) R) (hc : Continuous R)
    (hd : Dense D) (ht : DenseFrameTest r Q E ℓ U d H C ν D j) :
    ν = adaptedVolume (g τ) R := by
  obtain ⟨S₀, hs, hp, hν⟩ := curve_measure_ratio g ν φ hτ hφ he
  exact identify hR hc hs hp hν hd ht

/-- Move back to the original cover and its actual squared norms. -/
theorem originalCover {κ : Type*} {W : κ → X.Opens}
    {a : κ → X.functionField} {L B : κ → (Sℂ ⟶ X) → ℝ}
    (hsec : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (ht : WeightTransitions r W a B) (k : X → κ) (hk : ∀ x, x ∈ W (k x))
    (hw : ∀ i v, r v (IsLocalRing.closedPoint ℂ) ∈ W i → L i (r v) = B i (r v))
    (hR : IsKltRatio r Q E ℓ (W ∘ k) (a ∘ k) (L ∘ k) C h R)
    (hc : Continuous R) (hℓ : 0 < ℓ)
    (hp : ∀ i v, r v (IsLocalRing.closedPoint ℂ) ∈ (W ∘ k) i →
      0 < (L ∘ k) i (r v)) (hν : ν = adaptedVolume h R) :
    HermitianVolume r Q E ℓ W a B C ν := by
  rw [hermitian_volume_eq r Q E ℓ C hsec.1.1 ht k hk hw]
  exact (canonical_measure_iff hsec hR hc hℓ hk hp ν).mpr hν

/-- Apply in a fixed chart to a component of the difference of the two forms. -/
theorem zeroAtOfDense {Z : Type*} [TopologicalSpace Z] {x : Z} {B : Set Z}
    {f : Z → ℝ} (hd : Dense B) (hf : ContinuousAt f x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ B → f y = 0) : f x = 0 := by
  by_contra hn
  have hn' : ∀ᶠ y in 𝓝 x, f y ≠ 0 := hf.eventually_ne hn
  have hboth : {y | (y ∈ B → f y = 0) ∧ f y ≠ 0} ∈ 𝓝 x := he.and hn'
  obtain ⟨y, hy, hy'⟩ := hd.inter_nhds_nonempty hboth
  exact hy'.2 (hy'.1 hy)

open ComplexManifold.PotentialCurrent

/-- Transfer frame curvature on the actual patches through the measured density. -/
theorem originalSlope {κ : Type*} {W : κ → X.Opens} {a : κ → X.functionField}
    {L B : κ → (Sℂ ⟶ X) → ℝ}
    (hsec : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (ht : WeightTransitions r W a L) (ha : ∀ i, a i ≠ 0)
    (he : ∀ i v, r v (IsLocalRing.closedPoint ℂ) ∈ W i → L i (r v) = B i (r v))
    (hD : HasAdaptedChartDensity r Q E ℓ W a L C (adaptedDensity E h R))
    (hC : 0 < C) (hp : ∀ i v, r v (IsLocalRing.closedPoint ℂ) ∈ W i → 0 < L i (r v))
    (hw : ∀ i v, r v (IsLocalRing.closedPoint ℂ) ∈ W i →
      ContDiffAt ℝ ∞ ((fun y => L i (r y)) ∘ (chartAt F v).symm) (chartAt F v v))
    (hc : Continuous R) (hr : ∀ v, 0 < R v) (hν : ν = adaptedVolume h R)
    (χ : Form F V 2) (hχ : FrameSlope r W B ℓ χ) :
    DensitySlope ν E χ := by
  rw [hν]
  exact (class_slope_iff hsec ht ha hD hC hp hw hc hr χ).mp
    ((frame_slope_congr hsec.1.1 he ℓ χ).mpr hχ)

end MMPCheck.OneSlice
end
