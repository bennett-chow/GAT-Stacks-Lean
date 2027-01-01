/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.FiniteJetRealization
import RicciFlow.Analysis.Calculus.FiniteJetComposition
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth representatives of genuine finite manifold jets

Equality of actual finite scalar jets is invariant under changes of genuine
charts. A finite-Cn scalar function admits a global smooth representative
with all the same jets through n at a selected point, in every chart there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace FiniteManifoldJets
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem chart_factorization_eventually (f : M → ℝ) (p q : M) {x : M}
    (hp : x ∈ (extChartAt I p).source) (hq : x ∈ (extChartAt I q).source) :
    f ∘ (extChartAt I q).symm =ᶠ[𝓝 (extChartAt I q x)]
      (f ∘ (extChartAt I p).symm) ∘ (extChartAt I p ∘ (extChartAt I q).symm) := by
  have hc : ContinuousAt (extChartAt I q).symm (extChartAt I q x) :=
    (continuousOn_extChartAt_symm q _ ((extChartAt I q).map_source hq)).continuousAt
      ((isOpen_extChartAt_target q).mem_nhds ((extChartAt I q).map_source hq))
  have hm : ∀ᶠ y in 𝓝 (extChartAt I q x), (extChartAt I q).symm y ∈
      (extChartAt I p).source := hc.eventually
    ((isOpen_extChartAt_source (I := I) p).mem_nhds
      (by simpa only [(extChartAt I q).left_inv hq] using hp))
  filter_upwards [hm] with y hy
  simp only [Function.comp_apply, (extChartAt I p).left_inv hy]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Agreement of actual finite jets in one chart implies agreement in
every chart containing the point, at the same finite order. -/
theorem chart_jet_congr {n : ℕ} {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) n f) (hg : ContMDiff I 𝓘(ℝ, ℝ) n g)
    (p q : M) {x : M} (hp : x ∈ (extChartAt I p).source)
    (hq : x ∈ (extChartAt I q).source)
    (hjet : ∀ k ≤ n, iteratedFDeriv ℝ k (f ∘ (extChartAt I p).symm) (extChartAt I p x) =
      iteratedFDeriv ℝ k (g ∘ (extChartAt I p).symm) (extChartAt I p x)) :
    ∀ k ≤ n, iteratedFDeriv ℝ k (f ∘ (extChartAt I q).symm) (extChartAt I q x) =
      iteratedFDeriv ℝ k (g ∘ (extChartAt I q).symm) (extChartAt I q x) := by
  let z := extChartAt I q x
  let φ : E → E := extChartAt I p ∘ (extChartAt I q).symm
  have hz : z ∈ (extChartAt I q).target := (extChartAt I q).map_source hq
  have hφx : φ z = extChartAt I p x := by
    dsimp only [φ, z, Function.comp_apply]; rw [(extChartAt I q).left_inv hq]
  have hinv : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I q).symm z :=
    (contMDiffOn_extChartAt_symm q z hz).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hz)
  have hout : ContMDiffAt I 𝓘(ℝ, E) n (extChartAt I p) ((extChartAt I q).symm z) := by
    apply contMDiffAt_extChartAt'
    rw [← extChartAt_source I p]
    simpa only [z, (extChartAt I q).left_inv hq] using hp
  have hφ : ContDiffAt ℝ n φ z := (hout.comp z hinv).contDiffAt
  have hfp : ContDiffAt ℝ n (f ∘ (extChartAt I p).symm) (φ z) := by
    rw [hφx]
    exact ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ((extChartAt I p).map_source hp))
  have hgp : ContDiffAt ℝ n (g ∘ (extChartAt I p).symm) (φ z) := by
    rw [hφx]
    exact ((hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ((extChartAt I p).map_source hp))
  intro k hk
  rw [((chart_factorization_eventually f p q hp hq).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
    ((chart_factorization_eventually g p q hp hq).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  exact FiniteJetComposition.iteratedFDeriv_comp_congr (φ := φ) (x := z) hfp hgp hφ
    (fun j hj => by rw [hφx]; exact hjet j hj) hk

omit [I.Boundaryless] in
/-- Every globally smooth model function has a global smooth scalar
extension agreeing with its chart pullback near a selected chart point. -/
theorem exists_smooth_chart_extension (p : M) {x : M}
    (hx : x ∈ (extChartAt I p).source) (P : E → ℝ) (hP : ContDiff ℝ ∞ P) :
    ∃ u : C^∞⟮I, M; ℝ⟯, (u : M → ℝ) =ᶠ[𝓝 x] P ∘ extChartAt I p := by
  obtain ⟨β, _, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
    ((isOpen_extChartAt_source (I := I) p).mem_nhds hx)
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => β z * P (extChartAt I p z)) := by
    apply contMDiff_of_tsupport
    intro z hz
    have hz' := hβ (tsupport_mul_subset_left hz)
    exact β.contMDiffAt.mul (hP.contMDiff.contMDiffAt.comp z
      (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I p])))
  refine ⟨⟨_, hu⟩, ?_⟩
  filter_upwards [β.eventuallyEq_one] with z hz
  change β z * P (extChartAt I p z) = _
  change β z = 1 at hz
  simp only [hz, one_mul, Function.comp_apply]

/-- A finite-Cn scalar function has one globally smooth representative of
its n-jet at a point. The representative matches the actual jets in every
genuine chart through that point; the input requires only Cn regularity. -/
theorem exists_smooth_representative {n : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) n f) (x : M) :
    ∃ u : C^∞⟮I, M; ℝ⟯, ∀ p : M, x ∈ (extChartAt I p).source → ∀ k ≤ n,
      iteratedFDeriv ℝ k ((u : M → ℝ) ∘ (extChartAt I p).symm) (extChartAt I p x) =
        iteratedFDeriv ℝ k (f ∘ (extChartAt I p).symm) (extChartAt I p x) := by
  let z := extChartAt I x x
  have hxt : z ∈ (extChartAt I x).target := mem_extChartAt_target (I := I) x
  have hfc : ContDiffAt ℝ n (f ∘ (extChartAt I x).symm) z :=
    ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hxt)
  obtain ⟨P, hP, hjet⟩ := FiniteJetRealization.exists_smooth_jet_representative hfc
  obtain ⟨u, hu⟩ := exists_smooth_chart_extension x (mem_extChartAt_source (I := I) x) P hP
  have hinv : ContinuousAt (extChartAt I x).symm z :=
    (continuousOn_extChartAt_symm x z hxt).continuousAt
      ((isOpen_extChartAt_target x).mem_nhds hxt)
  have he : (u : M → ℝ) ∘ (extChartAt I x).symm =ᶠ[𝓝 z] P := by
    have he' : (u : M → ℝ) ∘ (extChartAt I x).symm =ᶠ[𝓝 z]
        (P ∘ extChartAt I x) ∘ (extChartAt I x).symm :=
      hu.comp_tendsto (by simpa only [z, extChartAt_to_inv] using hinv.tendsto)
    filter_upwards [he', (isOpen_extChartAt_target x).mem_nhds hxt] with y hy hyt
    simpa only [Function.comp_apply, (extChartAt I x).right_inv hyt] using hy
  refine ⟨u, fun p hp => chart_jet_congr (u.contMDiff.of_le (by simp)) hf x p
    (mem_extChartAt_source (I := I) x) hp (fun k hk => ?_)⟩
  exact ((he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds).trans (hjet k hk)

end FiniteManifoldJets
