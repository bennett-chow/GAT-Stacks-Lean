/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPrincipalFrame
import RicciFlow.VolumeDichotomy.SignedBandScalarDirection
import Mathlib.Data.Fin.Tuple.Sort

/-! # A potential-adapted principal basis in the order (top, lower, middle) -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Matrix
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Horizontal principal axes can be relabeled arbitrarily while fixing the
normal axis. The intrinsic horizontal form makes this valid for either orientation. -/
theorem reindex_horizontal_principal_basis (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (μ : Fin 3 → ℝ)
    (ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hd : pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ)
    (σ : Equiv.Perm (Fin 3)) :
    ∃ c : Module.Basis (Fin 4) ℝ (TangentSpace I x), c 0 = b 0 ∧
      (∀ i, c i.succ = b (σ i).succ) ∧
      (∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0) ∧
      pointwiseHorizontalHodgeMatrix g x (fun i => c i.succ) = Matrix.diagonal (μ ∘ σ) := by
  let π := ((finSuccEquiv 3).trans σ.optionCongr).trans (finSuccEquiv 3).symm
  let c := b.reindex π.symm
  have hv (i : Fin 4) : c i = b (π i) := b.reindex_apply _ _
  have h0 : c 0 = b 0 := by rw [hv]; simp [π]
  have hs (i : Fin 3) : c i.succ = b (σ i).succ := by rw [hv]; simp [π]
  have hc (i j : Fin 4) : g.inner x (c i) (c j) = if i=j then 1 else 0 := by
    simp only [hv, ho, π.injective.eq_iff]
  refine ⟨c, h0, hs, hc, ?_⟩
  ext i j
  rw [← intrinsicHorizontalCurvatureForm_eq_hodge_in_basis g x c hc, h0, hs, hs,
    intrinsicHorizontalCurvatureForm_eq_hodge_in_basis g x b ho, hd]
  simp only [Matrix.diagonal_apply, σ.injective.eq_iff, Function.comp_apply]

/-- The principal values occur in the same slots as the signed test:
μ₀=w, μ₁=u, μ₂=z with u≤z≤w. This also covers repeated eigenvalues. -/
theorem exists_ordered_horizontal_principal_basis (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (x : M) (ν : TangentSpace I x) (hν : g.inner x ν ν = 1) :
    ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (μ : Fin 3 → ℝ), b 0 = ν ∧
      (∀ i j, g.inner x (b i) (b j) = if i=j then 1 else 0) ∧
      pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ ∧
      μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 := by
  obtain ⟨b, μ, hb, ho, hd⟩ := exists_horizontal_principal_four_basis g hdim x ν hν
  let τ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  let σ := τ.trans (Tuple.sort μ)
  obtain ⟨c, h0, _, hc, hdiag⟩ := reindex_horizontal_principal_basis g x b μ ho hd σ
  refine ⟨c, μ ∘ σ, h0.trans hb, hc, hdiag, ?_, ?_⟩
  · exact Tuple.monotone_sort μ (show (0:Fin 3) ≤ 1 by decide)
  · exact Tuple.monotone_sort μ (show (1:Fin 3) ≤ 2 by decide)

section Model
variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) N} {f : C^∞⟮𝓘(ℝ, E), N; ℝ⟯}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The potential-adapted ordered principal frame and positive top floor exist
at every point of the exterior scalar band, with one threshold for the model. -/
theorem ordered_horizontal_top_floor_of_zero_avr (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {o : N} (hzero : BallVolumeRatioLimit g o 0)
    (κ : N → Kernel ℝ N) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ x, m ≤ metricScalarAt g x) :
    ∃ F : ℝ, 11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
        b 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (b i) (b j) = if i=j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧ m/7 ≤ μ 0 := by
  obtain ⟨F, hF, htop⟩ := original_horizontal_top_eigenvalue_lower_bound_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude hm hfloor
  refine ⟨F, hF, ?_⟩
  intro x hx hS
  have hgrad : 0 < normGradSqFun g f x := by linarith [hn.2.2 x]
  obtain ⟨b, μ, hb, ho, hd, hu, hz⟩ := exists_ordered_horizontal_principal_basis g hdim x _
    (potentialUnitNormal_unit g f x hgrad)
  refine ⟨b, μ, hb, ho, hd, hu, hz, htop x hx hS b ho hb (μ 1) (μ 2) (μ 0) ?_ (by linarith)⟩
  rw [hd, Matrix.trace_diagonal, Fin.sum_univ_three]
  ring

end Model
end RicciFlow.VolumeDichotomy
