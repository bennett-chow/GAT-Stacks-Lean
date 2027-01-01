/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the two returned endpoint forms.
-/
import AtlasPath
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbc

/-! # The endpoint forms are fixed by their prescribed germs

The application first takes ambient potentials and then returns the
endpoint forms on its regular locus. Recover each form on tangent pairs
before using the scalar path. Use the same map at the two endpoints.
-/

noncomputable section

open Set Filter Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology
open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri
open private bc_transport from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbc

namespace MMPCheck

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V U : Type*} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace F V] [ChartedSpace F U]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ U] [T2Space U]

attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- Identify the returned form from the actual germs. The potential is
only evaluated near its center, so choices away from the patch are immaterial. -/
theorem atlas_endpoint (b : V ≃ₘ⟮II, II⟯ U) (hj : ContMDiff IC IC ∞ b)
    {P : U → U → ℝ} {A : Form F U 2} (hp : nativeDiscPointModel P A)
    {H : V → V → ℝ} {C : Form F V 2} (hc : nativeDiscPointModel H C)
    (he : ∀ x, P (b x) ∘ b =ᶠ[𝓝 x] H x) :
    C = pullback b b.contMDiff A := by
  apply ContMDiffSection.ext
  intro x
  have pair (u w : TangentSpace II x) :
      C x ![u, w] = pullback b b.contMDiff A x ![u, w] := by
    rw [(hc.2 x).2, pluri_pair, (hp.2 (b x)).2]
    exact (bc_transport b hj x _ _ (hp.2 (b x)).1 (he x) u w).symm
  ext t
  have hv : ![t 0, t 1] = t := by funext i; fin_cases i <;> rfl
  simpa only [hv] using pair (t 0) (t 1)

/-- Identify the slope before supplying the scalar data. Once the application
returns its metric, the same pullback realizes every proper time. -/
theorem atlas_endpoints [T2Space V] (b : V ≃ₘ⟮II, II⟯ U) (hj : ContMDiff IC IC ∞ b)
    {T : ℝ} {P R : U → U → ℝ} {A B : Form F U 2}
    (hp : nativeDiscPointModel P A) (hr : nativeDiscPointModel R B)
    {H K : V → V → ℝ} {C D : Form F V 2}
    (hc : nativeDiscPointModel H C) (hd : nativeDiscPointModel K D)
    (hP : ∀ x, P (b x) ∘ b =ᶠ[𝓝 x] H x) (hR : ∀ x, R (b x) ∘ b =ᶠ[𝓝 x] K x)
    {φ ν : ℝ → C^∞⟮II, U; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II U}
    (hpath : nativeDiscPointPath T A (T⁻¹ • (B - A)) g φ ν) :
    let G := fun t => Diffeomorph.pullbackMetricCross (g t) b
    let f := fun t => (⟨(φ t) ∘ b, (φ t).contMDiff.comp b.contMDiff⟩ : C^∞⟮II, V; ℝ⟯)
    let k := fun t => (⟨(ν t) ∘ b, (ν t).contMDiff.comp b.contMDiff⟩ : C^∞⟮II, V; ℝ⟯)
    (C = pullback b b.contMDiff A) ∧ (D = pullback b b.contMDiff B) ∧
    nativeDiscPointPath T C (T⁻¹ • (D - C)) G f k ∧
    ∀ h : ℝ → SmoothRiemannianMetric II V,
      (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ v w : TangentSpace II x,
        (h t).inner x v w = localDdc (fun y =>
          (1 - t / T) * (H x y - 0) + t / T * (K x y - (0 + T * 0)) + φ t (b y))
            x v (J x w)) → EqOn h G (Ioo 0 T) := by
  intro G f k
  have ha := atlas_endpoint b hj hp hc hP
  have hb := atlas_endpoint b hj hr hd hR
  have he : pullback b b.contMDiff (T⁻¹ • (B - A)) = T⁻¹ • (D - C) := by
    rw [ha, hb, pullback_smul, sub_eq_add_neg, ← neg_one_smul ℝ A, pullback_add,
      pullback_smul, neg_one_smul, ← sub_eq_add_neg]
  have ht : nativeDiscPointTransport b g G := by
    intro t x v w
    exact Diffeomorph.pullbackMetricCross_inner (g t) b x v w
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [← he, ha]
    exact (native_disc_marking_pointpath F b hj T A _ g φ ν G ht hpath).2.2
  intro h hh
  rw [ha] at hc
  rw [hb] at hd
  exact (atlas_path b hj hc hd hpath (h := h) hh).2

end MMPCheck

end
