/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTripleMaximum
import OriginalDiscParabolicContactSources

/-! # A local square bound for the moving connection -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

/-- A spacetime cutoff vanishes at the initial time and away
from the interior of the spatial test set. The ceiling depends on
the cost K alone. The comparison interval is entirely regular. -/
def nativeDiscTripleBoundContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → (∀ t ∈ D.regular, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
  ∀ x : M,
    let c := chartAt E x
    let α := fun r =>
      DifferentialForm.chartPullback c (canonicalFundamentalForm (S.family.metric r))
    let b := Tensor.Coordinates.chartModelBasis E
    ∀ G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ, (∀ r p a d, G r p a d = α r p ![a, Complex.I • d]) →
    ∀ (s τ R K : ℝ) (V : Set E) (ρ : ℝ → E → ℝ),
      Icc s τ ⊆ D.regular → IsCompact V → V ⊆ c.target → 1 ≤ K →
      ContinuousOn (Function.uncurry ρ) (Icc s τ ×ˢ V) → (∀ z ∈ V, ρ s z = 0) →
      (∀ t ∈ Icc s τ, ∀ z ∈ V, ρ t z ≠ 0 → V ∈ 𝓝 z) →
      (∀ t ∈ Icc s τ, ∀ z ∈ V, ∀ a, G t z a a = 1 → ‖a‖ ≤ R) →
      (∀ t ∈ Icc s τ, ∀ z ∈ V, ContDiffAt ℝ ∞ (ρ t) z ∧ |ρ t z| ≤ K ∧
        (∑ i, G t z (b i) (b i)) ≤ K ∧
        (∀ v, G t z v v = 1 → (∑ i, (b.repr v i) ^ 2) ≤ K) ∧
        ∀ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
          Matrix.of (fun i j => G t z (e i) (e j)) = 1 →
          (∑ i, (fderiv ℝ (ρ t) z (e i)) ^ 2) ≤ K ∧
          ∃ k, HasDerivAt (fun r => ρ r z) k t ∧ |k + nativeMetricTrace e z (ρ t)| ≤ K) →
      ∀ t ∈ Icc s τ, ∀ z ∈ V, ∀ a d v,
        (ρ t z * G t z (nativeKahlerGamma (G t) z v d) a) ^ 2 ≤
          nativeTraceCeiling K * (G t z a a * G t z d d * G t z v v)

open private scale_component field_contact from RicciFlow.Geometry.Flow.RicciFlow.NativeAffineBall
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
open private clock_metric_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockSolution

private lemma triple_clock_max {U : Set E} (G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ)
    (ρ T : ℝ → E → ℝ) (s t A m : ℝ) (z a d v : E) (hz : z ∈ U)
    (hg : ∀ r ∈ Icc s t, nativePositiveChart U (G r))
    (ha : G t z a a = 1) (hd : G t z d d = 1) (hv : G t z v v = 1)
    (h : ∀ r ∈ Icc s t, ∀ i j k, G r z i i = 1 → G r z j j = 1 → G r z k k = 1 →
      (ρ r z * G r z (nativeKahlerGamma (G r) z k j) i) ^ 2 + A * T r z ≤ m) :
    let P := nativeParallelField (G t) z
    let N := fun r u => G r z (P u z) (P u z)
    let B := fun r => nativeConnectionComponent (G r) (P a) (P d) (P v) z
    m = (ρ t z * B t) ^ 2 + A * T t z →
    IsMaxOn (fun r => (ρ r z * B r) ^ 2 + (A * T r z - m) * (N r a * N r d * N r v))
      (Icc s t) t := by
  intro P N B hm r hr
  have hP (u) : P u z = u := by simp [P, nativeParallelField]
  have hp (u) (hu : G t z u u = 1) : 0 < G r z u u := by
    apply ((hg r hr).2 z hz).2 u
    rintro rfl
    simp at hu
  have hs := (native_kahler_connection E U (G r) (hg r hr) z hz).2.2.1
  have hB (l) : B l = G l z (nativeKahlerGamma (G l) z v d) a := by
    simp only [B, nativeConnectionComponent, hP]
  have hb := scale_component (G r z) (nativeKahlerGamma (G r) z) hs (ρ r z) (m - A * T r z)
    (fun i j k hi hj hk => le_sub_iff_add_le.mpr (h r hr i j k hi hj hk)) a d v
    (hp a ha) (hp d hd) (hp v hv)
  simp only [mem_ofPred_eq, N, hP, ha, hd, hv, mul_one]
  rw [hB r]
  linarith only [hb, hm]

omit [SigmaCompactSpace M] in
/-- Select one winning tuple in the closed cylinder, then use
the same triple in space and through every preceding clock. -/
theorem native_disc_triple_bound {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscTripleBoundContract S := by
  intro hS hg x c α b G he s τ R K V ρ hI hc hu hk hρ h₀ hi hr hb
  obtain ⟨G', he', _, hs, h⟩ := native_disc_physical_rates S hS hg x
  have heq : G' = G := by
    ext r p l j
    exact (he' r p l j).trans (he r p l j).symm
  subst G'
  let W := Icc s τ ×ˢ V
  have hW : W ⊆ D.regular ×ˢ c.target := Set.prod_mono hI hu
  let T := fun r p => ∑ i, G r p (b i) (b i)
  let A := nativeTraceWeight K
  have hk₀ := zero_le_one.trans hk
  have hA : 0 ≤ A := by unfold A nativeTraceWeight; positivity
  have hT : ContinuousOn (Function.uncurry T) W :=
    (ContDiffOn.sum (fun i _ => hs (b i) (b i))).continuousOn.mono hW
  intro r hrr p hp
  have hpos := (h r (hI hrr)).1
  have hunit (a d v : E) (ha : G r p a a = 1) (hd : G r p d d = 1) (hv : G r p v v = 1) :
      (ρ r p * G r p (nativeKahlerGamma (G r) p v d) a) ^ 2 ≤ nativeTraceCeiling K := by
    obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, l, j, k, hl, hj, hkv, hmax⟩ :=
      native_disc_triple_maximum D.regular c.target G W (Function.uncurry ρ)
        (Function.uncurry T) R A c.open_target (isCompact_Icc.prod hc) hW
        (fun u h' => (h u h').1) hs hρ hT (fun q hq => hr _ hq.1 _ hq.2)
        (r, p) ⟨hrr, hp⟩ a d v ha hd hv
    let m := (ρ t z * G t z (nativeKahlerGamma (G t) z k j) l) ^ 2 + A * T t z
    have ht₀ : 0 ≤ T r p := Finset.sum_nonneg fun i _ =>
      ((hpos.2 p (hu hp)).2 (b i) (b.ne_zero i)).le
    refine (le_add_of_nonneg_right (mul_nonneg hA ht₀)).trans
      ((hmax (r, p) ⟨hrr, hp⟩ a d v ha hd hv).trans ?_)
    change m ≤ nativeTraceCeiling K
    obtain ⟨hsρ, hrρ, htr, hw, hecost⟩ := hb t ht z hz
    by_cases hn : ρ t z = 0
    · have hbig : A * K ≤ nativeTraceCeiling K := by
        unfold nativeTraceCeiling
        exact le_add_of_nonneg_left
          (mul_nonneg (sq_nonneg K) (add_nonneg (by positivity) (mul_nonneg hA hk₀)))
      simp only [m, hn, zero_mul, sq, zero_add]
      exact (mul_le_mul_of_nonneg_left htr hA).trans hbig
    have hst : s < t := lt_of_le_of_ne ht.1 fun h' => hn (by rw [← h', h₀ z hz])
    have hreg := hI ht
    have hΩ : ∀ y, PosAt (canonicalFundamentalForm (S.family.metric t)) y := by
      intro y u hne
      rw [← clock_metric_pair _ (hg t hreg)]
      exact (S.family.metric t).pos y u hne
    obtain ⟨e, heo⟩ := (native_chart_trace _ (hermitian_reference _ (hg t hreg).1).1
      hΩ (hg t hreg).2 x (G t) (he t)).1 z (hu hz)
    obtain ⟨hgrad, dρ, hder, hcost⟩ := hecost e heo
    obtain ⟨hval, hloc⟩ := field_contact c.target V (G t) (h t hreg).1 hu (ρ t) (T t) A
      z hz (hi t ht z hz hn) l j k hl hj hkv (fun y hy => hmax (t, y) ⟨ht, hy⟩)
    refine native_disc_flow_contact S hS hg x G he t hreg z (hu hz) e heo l j k hl hj hkv
      ρ s K m dρ hst hk hsρ hder hrρ hcost hgrad htr (hw k hkv) hval hloc ?_
    have hsub : Icc s t ⊆ Icc s τ := Icc_subset_Icc_right ht.2
    exact triple_clock_max G ρ T s t A m z l j k (hu hz) (fun u h' => (h u (hI (hsub h'))).1)
      hl hj hkv (fun u h' => hmax (u, z) ⟨hsub h', hz⟩) hval
  intro a d v
  have hsym := (native_kahler_connection E c.target (G r) hpos p (hu hp)).2.2.1
  have hq := (hpos.2 p (hu hp)).2
  by_cases ha : a = 0
  · simp [ha]
  by_cases hd : d = 0
  · simp [hd]
  by_cases hv : v = 0
  · rw [hsym v d]
    simp [hv]
  exact scale_component (G r p) (nativeKahlerGamma (G r) p) hsym (ρ r p) (nativeTraceCeiling K)
    hunit a d v (hq a ha) (hq d hd) (hq v hv)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_triple_bound))

end DifferentialGeometry.PDE.RicciFlow
end
