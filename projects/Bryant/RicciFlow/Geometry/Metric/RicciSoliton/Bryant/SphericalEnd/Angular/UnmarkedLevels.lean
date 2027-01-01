/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedGraphCharts
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedRoundPatch

/-! # True marked potential levels along a spatially cylindrical subsequence

The only convergence input here is ordinary smooth convergence of spatial
metric coefficients in cylindrical charts. The signed axial potential, the
exact level graphs, and their factorization through the given normal marking
are obtained in the proof.
-/
open Set Filter Manifold Metric Function
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
noncomputable section
namespace BryantBlueprint.SphericalEnd

private theorem graphs_of_signed_axis
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {D : Set (P × ℝ)} (hD : IsOpen D) (h0 : ((0 : P), (0 : ℝ)) ∈ D)
    {F : ℕ → P × ℝ → ℝ} (hF : ∀ n, ContDiff ℝ ∞ (F n)) (hcenter : ∀ n, F n 0 = 0)
    {t : ℝ} (ht : t = 1 ∨ t = -1)
    (h : MapCInfConvergenceOnCompacts D F (fun z => t * z.2)) :
    Nonempty (CenteredCylindricalGraphs F D) := by
  have hsign : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  have hlim : (fun z : P × ℝ => t * (t * z.2)) = Prod.snd := by
    funext z
    rcases ht with rfl | rfl <;> ring
  have h' := h.mulLeft (g := fun _ => t) contDiff_const hF (contDiff_const.mul contDiff_snd)
  rw [hlim] at h'
  obtain ⟨A⟩ := exists_centered_cylindrical_graphs hD h0
    (Eventually.of_forall fun n => (contDiff_const.mul (hF n)).contDiffOn) h'
    (fun n => by change t * F n 0 = 0; rw [hcenter, mul_zero])
  exact ⟨{ A with
    zero := fun n p hp => (mul_eq_zero.mp (A.zero n p hp)).resolve_left hsign
    unique := fun n p hp z hz => by
      simpa only [mul_eq_zero, hsign, false_or] using A.unique n p hp z hz }⟩

end BryantBlueprint.SphericalEnd

namespace BryantBlueprint.NormalEndChart
open BryantBlueprint.SphericalEnd
local notation "V₄" => Euc 4
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "J" => 𝓘(ℝ, V)
local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₃" => 𝓡 3
local notation "S" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (C : NormalEndChart g f)

/-- Smooth graphs through the prescribed points in a single angular domain,
with actual charts of the fixed, normally marked sphere. -/
theorem exists_marked_level_graphs_of_spatial_round_limit
    (hs : PositiveSolitonChart g f) {U K : Set V} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hconv : Convex ℝ K) (h₀ : (0 : V) ∈ interior K)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hc₀ : Tendsto c atTop (𝓝 0))
    (φ : ℕ → V → M) (hφ : ∀ n, IsLocalDiffeomorph J I₄ ∞ (φ n))
    (hi : ∀ n, InjOn (φ n) (interior K))
    (a : ℝ) (ha : 0 < a) (e : E₃ → S) (he : IsLocalDiffeomorph I₃ I₃ ∞ e)
    (hg : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n => chartGramOnE (spatialChartMetric g (c n) (hc n) (φ n) (hφ n)) 0 i j)
      (chartGramOnE (roundPatchMetric a ha e he) 0 i j))
    (s : ℕ → Ioi C.start) (q : ℕ → S)
    (hcenter : ∀ n, φ n 0 = C.levelSphereMap (s n) (q n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ G : CenteredCylindricalGraphs
          (fun n => ⇑(spatialChartPotential f (c (σ n)) (φ (σ n)) (hφ (σ n)))) (interior K),
      ∃ b : E₃ → E₃, ContDiff ℝ ∞ b ∧ b 0 = 0 ∧ (∀ x, b x ∈ G.angular) ∧
        (∀ x, Injective (mfderiv I₃ I₃ b x)) ∧
        ∀ n, ∃ d : CenteredLevelChart (q (σ (n + G.start))), ∀ x,
          C.levelSphereMap (s (σ (n + G.start))) (d.chart x) =
            φ (σ (n + G.start)) (G.graph n (b x)) := by
  have H (x : V) := roundPatch_axis a ha e he x
  obtain ⟨σ, hσ, t, ht, huv⟩ :=
    exists_signed_spatialChartPotential hs.toSteadySolitonEquations hU hK hKU hconv
    (interior_subset h₀) c hc hc₀ φ hφ (roundPatchMetric a ha e he) hg
    (fun x _ => (H x).1) (fun x _ => (H x).2.1) (fun x _ => (H x).2.2)
  let F := fun n => spatialChartPotential f (c (σ n)) (φ (σ n)) (hφ (σ n))
  have hz (n : ℕ) : F n 0 = 0 := centeredPotential_center _ _
  obtain ⟨G⟩ := graphs_of_signed_axis (F := fun n => ⇑(F n)) isOpen_interior h₀
    (fun n => (F n).contMDiff.contDiff) hz ht huv
  refine ⟨σ, hσ, G, ?_⟩
  apply C.exists_marked_charts_of_cylindrical_graphs isOpen_interior G (s ∘ σ) (q ∘ σ) (φ ∘ σ)
    (fun n => (hφ (σ n)).contMDiff.contMDiffOn) (fun n => hi (σ n))
    (fun n x _ => ((hφ (σ n)).mfderivToContinuousLinearEquiv (by simp) x).injective) _
    (fun n => hcenter (σ n))
  intro n x _ h
  change c (σ n) * (f (φ (σ n) x) - f (φ (σ n) 0)) = 0 at h
  change f (φ (σ n) x) = (s (σ n) : ℝ)
  rw [sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hc _).ne'), hcenter]
  change f (C.chart _) = _
  rw [C.potential_eq _ (C.ray_mem (s (σ n)).prop (norm_eq_of_mem_sphere (q (σ n))))]
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos (C.start_pos.trans (s (σ n)).prop),
    norm_eq_of_mem_sphere]

end BryantBlueprint.NormalEndChart
