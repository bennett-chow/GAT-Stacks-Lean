/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
import RicciFlow.Analysis.Calculus.ConvexLogCutoff
import DifferentialGeometry.Geometry.Operator.HessianComposition

/-! # Compact plateaux with arbitrarily small negative Levi part -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open ComplexManifold ComplexManifold.PotentialCurrent
local notation "II" => 𝓘(ℝ, E)

local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Properness and a fixed Levi lower bound suffice. No bound on the
gradient of the logarithm at infinity is required. -/
def nativeLeviCutoffsContract (h : SmoothRiemannianMetric II M) : Prop :=
  let η := canonicalFundamentalForm h
  CanonicalKahlerPotential.IsKahler h →
  ∀ (L : Sc) (C : ℝ), (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    0 ≤ C → IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • η) →
      nativeSmallLeviCutoffs η

open DifferentialGeometry.Analysis.ConvexLogCutoff
open private ddc_sub from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass

private def dd (u : Sc) := manifoldDdc J u u.contMDiff

private def shift (u : Sc) (r : ℝ) : Sc := u + ⟨fun _ => r, contMDiff_const⟩

private def posPart (u : Sc) : Sc := ⟨fun x => rho (u x), rho_spec.1.contMDiff.comp u.contMDiff⟩

private def translate (u : Sc) (r : ℝ) : Sc := posPart (shift u r)

omit [T2Space M] in
private lemma dd_shift (u : Sc) (r : ℝ) : dd (shift u r) = dd u := by
  have h := manifoldDdc_add J u.contMDiff (contMDiff_const (c := r)) (shift u r).contMDiff
  rw [manifoldDdc_const, add_zero] at h
  exact h

omit [T2Space M] in
private lemma dd_diff (u w : Sc) (c : ℝ) : dd (c • (u - w)) = c • (dd u - dd w) := by
  have h := manifoldDdc_smul J c (u - w).contMDiff (c • (u - w)).contMDiff
  rw [ddc_sub] at h
  exact h

omit [T2Space M] in
private lemma dd_eq (u : Sc) : dd u = DifferentialForm.exteriorDerivative (canonicalDC u) := by
  unfold dd manifoldDdc
  rw [eq_manifoldDc_of_apply J u.contMDiff (canonicalDC_apply u)]

private lemma dd_diagonal (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (u : Sc) (x : M) (v : TangentSpace II x) :
    dd u x ![v, J x v] = (hessFun h u x v v + hessFun h u x (J x v) (J x v)) / 2 := by
  rw [dd_eq]
  exact exteriorDerivative_canonicalDC_twisted h hh.1 hh.2 u x v v

private lemma convex_lower (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (u : Sc) (x : M) (v : TangentSpace II x) :
    deriv rho (u x) * dd u x ![v, J x v] ≤ dd (posPart u) x ![v, J x v] := by
  rw [dd_diagonal h hh, dd_diagonal h hh]
  have hs (w : TangentSpace II x) : deriv rho (u x) * hessFun h u x w w ≤
      hessFun h (posPart u) x w w := by
    change _ ≤ hessFun h (fun y => rho (u y)) x w w
    rw [hessFun_comp h rho_spec.1 u.contMDiff]
    have hp := rho_spec.2.2.2.2.2.1 (u x)
    exact le_add_of_nonneg_left (by rw [mul_assoc]; exact mul_nonneg hp (mul_self_nonneg _))
  linarith only [hs v, hs (J x v)]

private lemma dd_invariant (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h) (u : Sc) :
    ∀ x v w, dd u x ![J x v, J x w] = dd u x ![v, w] := by
  rw [dd_eq]
  exact exteriorDerivative_canonicalDC_real11 h hh.1 hh.2 u

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma translated_support (L : Sc) (hk : ∀ z, IsCompact {x | L x ≤ z}) (r : ℝ) :
    HasCompactSupport (⇑(translate (-L) r)) := by
  refine (hk r).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ (hk r).isClosed
  intro x hx
  by_contra hn
  change ¬ L x ≤ r at hn
  apply hx
  change rho (-L x + r) = 0
  exact rho_spec.2.2.1 _ (by linarith)

private lemma fixed_upper (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h) (u : Sc) (hu : HasCompactSupport (⇑u)) :
    ∃ B : ℝ, 0 < B ∧ IsSemipositive11 (B • canonicalFundamentalForm h - dd u) := by
  have hs : VanishesOff (DifferentialForm.ofFunction u u.contMDiff) (tsupport (⇑u)) := by
    intro x hx
    ext v
    change u x = 0
    exact image_eq_zero_of_notMem_tsupport hx
  have hv := vanishesOff_castForm_formDdc jPullbackSmooth (rfl : 0 + 2 = 2) hu hs
  rw [castForm_rfl, formDdc_ofFunction] at hv
  obtain ⟨B, hb, _, hB⟩ := CompactMixedSquareBound.exists_compact_real11_domination h hh.1
    (dd u) (dd_invariant h hh u) hu hv
  exact ⟨B, hb, hB⟩

private lemma moving_lower (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h) (u : Sc) (C : ℝ) (hc : 0 ≤ C)
    (he : IsSemipositive11 (dd u + C • canonicalFundamentalForm h)) (r : ℝ)
    (x : M) (v : TangentSpace II x) :
    -(C * canonicalFundamentalForm h x ![v, J x v]) ≤ dd (translate u r) x ![v, J x v] := by
  have hd := rho_spec.2.2.2.2.1 (shift u r x)
  have hp := mul_nonneg hc ((hermitian_reference h hh.1).2 x v)
  have he' : 0 ≤ dd u x ![v, J x v] + C * canonicalFundamentalForm h x ![v, J x v] :=
    he.2 x v
  apply le_trans _ (convex_lower h hh (shift u r) x v)
  rw [dd_shift]
  linarith only [mul_nonneg hd.1 he', mul_le_mul_of_nonneg_right hd.2 hp]

private lemma profile_range (x r t : ℝ) (ht : r < t) :
    (t - r)⁻¹ * (rho (x + t) - rho (x + r)) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨y, _, hy⟩ := exists_deriv_eq_slope rho (add_lt_add_right ht x)
    rho_spec.1.continuous.continuousOn (rho_spec.1.differentiable (by simp)).differentiableOn
  rw [show x + t - (x + r) = t - r by ring, ← inv_mul_eq_div] at hy
  rw [← hy]
  exact rho_spec.2.2.2.2.1 y

private def plateau (u : Sc) (r t : ℝ) : Sc :=
  (t - r)⁻¹ • (translate u t - translate u r)

private lemma plateau_levi (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h) (u : Sc) {C B ε r t : ℝ} (hc : 0 ≤ C)
    (he : IsSemipositive11 (dd u + C • canonicalFundamentalForm h))
    (hb : IsSemipositive11 (B • canonicalFundamentalForm h - dd (translate u r)))
    (ht : r < t) (hε : C + B ≤ ε * (t - r)) :
    IsSemipositive11 (dd (plateau u r t) + ε • canonicalFundamentalForm h) := by
  let η := canonicalFundamentalForm h
  have hp := hermitian_reference h hh.1
  constructor
  · intro x v w
    let a := dd (plateau u r t)
    change a x ![J x v, J x w] + ε * η x ![J x v, J x w] = a x ![v, w] + ε * η x ![v, w]
    exact congrArg₂ (· + ·) (dd_invariant h hh _ x v w) (congrArg (ε * ·) (hp.1 x v w))
  intro x v
  let z := ![v, J x v]
  have hm := moving_lower h hh u C hc he t x v
  have hu := hb.2 x v
  rw [sub_eq_add_neg] at hu
  change 0 ≤ B * η x z + (-1) * dd (translate u r) x z at hu
  have h0 : 0 ≤ η x z := hp.2 x v
  change -(C * η x z) ≤ dd (translate u t) x z at hm
  change 0 ≤ dd (plateau u r t) x z + ε * η x z
  unfold plateau
  rw [dd_diff, sub_eq_add_neg]
  change 0 ≤ (t - r)⁻¹ * (dd (translate u t) x z + (-1) * dd (translate u r) x z) + ε * η x z
  rw [← neg_le_iff_add_nonneg, inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr ht)]
  linarith only [hm, hu, mul_le_mul_of_nonneg_right hε h0]

/-- Fix the inner translate on the prescribed compact. Its upper Levi cost
is then frozen, so the outer translate can absorb it at any tolerance. -/
theorem native_levi_cutoffs (h : SmoothRiemannianMetric II M) :
    nativeLeviCutoffsContract h := by
  intro hh L C hk hc he K hK ε hε
  obtain ⟨R, hr⟩ := hK.exists_bound_of_continuousOn L.contMDiff.continuous.continuousOn
  let r := R + 1
  have hs := translated_support L hk
  obtain ⟨B, hb, hu⟩ := fixed_upper h hh (translate (-L) r) (hs r)
  let t := r + (C + B) / ε
  have ht : r < t := lt_add_of_pos_right _ (by positivity)
  have hd : C + B ≤ ε * (t - r) := by
    dsimp only [t]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hε.ne']
  refine ⟨plateau (-L) r t, ?_, fun x => profile_range (-L x) r t ht, ?_,
    plateau_levi h hh (-L) hc he hu ht hd⟩
  · exact ((hs t).sub (hs r)).mul_left (f := fun _ => (t - r)⁻¹)
  intro x hx
  obtain ⟨c, _, hu'⟩ := rho_spec.2.2.2.2.2.2
  have hx' : L x ≤ R := le_trans (le_abs_self _) (hr x hx)
  have ha : 1 ≤ -L x + r := by dsimp only [r]; linarith
  change (t - r)⁻¹ * (rho (-L x + t) - rho (-L x + r)) = 1
  rw [hu' _ (by linarith), hu' _ ha, show -L x + t - c - (-L x + r - c) = t - r by ring,
    inv_mul_cancel₀ (sub_pos.mpr ht).ne']

end DifferentialGeometry.PDE.RicciFlow
end
