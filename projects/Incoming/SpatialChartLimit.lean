/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCompactInputs

/-! # The limit form and its physical volume -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open scoped Matrix.Norms.Elementwise
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

local notation "Met" => SmoothRiemannianMetric I G

open DifferentialGeometry.CheegerGromovCompactness

open Manifold IsManifold
open private dir_eval from RicciFlow.Geometry.Flow.RicciFlow.NativeDirectionalMaximum
open private chart_frames chart_gram_eq from OriginalBallAtlasSources
open private gram_density from OriginalGramFrameSources

private theorem second_limit (x : G) (U : Set E) (u : ℕ → Sc) (v : Sc)
    (op : IsOpen U) (sub : U ⊆ (chartAt E x).target)
    (conv : MapCInfConvergenceOnCompacts U (fun j => u j ∘ (chartAt E x).symm)
      (v ∘ (chartAt E x).symm)) (y : E) (hy : y ∈ U) (a : E) :
    Tendsto (fun j => fderiv ℝ (fderiv ℝ (u j ∘ (chartAt E x).symm)) y a a) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (v ∘ (chartAt E x).symm)) y a a)) := by
  let p := ((chartAt E x).symm : E → G)
  have reg (w : Sc) : ContDiffOn ℝ ∞ (w ∘ p) U := by
    intro z hz
    exact (native_chart_ddc x w z (sub hz)).1.contDiffWithinAt
  have der (w : Sc) : ContDiffOn ℝ ∞ (fderiv ℝ (w ∘ p)) U := by
    intro z hz
    exact ((native_chart_ddc x w z (sub hz)).1.fderiv_right (m := ∞)
      (by simp)).contDiffWithinAt
  have h₁ := conv.fderivOn op (fun j => reg (u j)) (reg v)
  have h₂ := h₁.fderivOn op (fun j => der (u j)) (der v)
  have at_y := (tendstoUniformlyOn_of_cPConvergence
    (h₂ {y} isCompact_singleton (singleton_subset_iff.mpr hy) 0)).tendsto_at (mem_singleton y)
  have ev : Continuous (fun L : Bilin => L a a) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  exact (ev.tendsto _).comp at_y

private theorem diagonal_limit (x : G) (U : Set E) (θ : Form₂) (u : ℕ → Sc) (v : Sc)
    (op : IsOpen U) (sub : U ⊆ (chartAt E x).target)
    (conv : MapCInfConvergenceOnCompacts U (fun j => u j ∘ (chartAt E x).symm)
      (v ∘ (chartAt E x).symm)) (y : E) (hy : y ∈ U) (a : E) :
    Tendsto (fun j => spatialTensor x (spatialMAForm θ (u j)) y a a) atTop
      (𝓝 (spatialTensor x (spatialMAForm θ v) y a a)) := by
  let p := ((chartAt E x).symm : E → G)
  let H := fun (w : Sc) (d : E) => fderiv ℝ (fderiv ℝ (w ∘ p)) y d d
  have eq (w : Sc) : spatialTensor x (spatialMAForm θ w) y a a =
      spatialTensor x θ y a a + (H w a + H w (Complex.I • a)) / 2 :=
    congrArg (fun r : ℝ => spatialTensor x θ y a a + r) ((native_chart_ddc x w y (sub hy)).2 a)
  have h := second_limit x U u v op sub conv y hy
  simp only [eq]
  exact tendsto_const_nhds.add (((h a).add (h (Complex.I • a))).div_const 2)

/-- Transfer the lower comparison to every nonzero vector and
polarize the chart limit in a single frame for the determinant. -/
theorem spatial_chart_limit (x : G) (U : Set E) (θ : Form₂) (u : ℕ → Sc) (v : Sc) :
    SpatialChartLimit x U θ u v := by
  unfold SpatialChartLimit
  intro c p op sub ht _ cl _ lower conv y hy
  obtain ⟨R,hR,ord⟩ := lower
  let T := fun w => spatialTensor x (spatialMAForm θ w) y
  have diag (a : E) : Tendsto (fun j => T (u j) a a) atTop (𝓝 (T v a a)) :=
    diagonal_limit x U θ u v op sub conv y hy a
  constructor
  · intro w hw
    have hc : c.MDifferentiable I I := mdifferentiable_chart x
    let e : E ≃ₗ[ℝ] E := (hc.symm.mfderiv (sub hy)).toLinearEquiv
    obtain ⟨a,ha⟩ := e.surjective w
    have hn : a ≠ 0 := by
      rintro rfl
      exact hw (ha.symm.trans (map_zero e))
    have bound : ‖a‖ ^ 2 ≤ R * T v a a :=
      le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.mul (diag a))
        (Eventually.of_forall fun j => ord j y hy a)
    have pos := pos_of_mul_pos_right ((sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)).trans_le bound)
      (zero_le_one.trans hR)
    rw [← ha]
    exact (dir_eval x y (sub hy) a (spatialMAForm θ v)).symm ▸ pos
  · have sym (w : Sc) (a b : E) : T w a b = T w b a := by
      have ho := isReal11_add ht (isReal11_manifoldDdc w.contMDiff)
      have close : DifferentialForm.exteriorDerivative (spatialMAForm θ w) = 0 := by
        unfold spatialMAForm manifoldDdc
        rw [DifferentialForm.exteriorDerivative_add,cl,DifferentialForm.exteriorDerivative_sq,
          zero_add]
      exact (native_chart_swap (spatialMAForm θ w) ho close x).1.2.2.1 y (sub hy) a b
    have component (a b : E) : Tendsto (fun j => T (u j) a b) atTop (𝓝 (T v a b)) := by
      have eq (w : Sc) : T w a b = (T w (a+b) (a+b) - T w a a - T w b b) / 2 := by
        simp only [map_add, add_apply]
        linarith only [sym w a b]
      rw [eq v]
      exact ((((diag (a+b)).sub (diag a)).sub (diag b)).div_const 2).congr (fun j => (eq _).symm)
    let b := Module.finBasis ℝ E
    obtain ⟨e,he⟩ := chart_frames x b
    let A := fun w => spatialGram x b (spatialMAForm θ w) y
    have hm : Tendsto (fun j => A (u j)) atTop (𝓝 (A v)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => component (b i) (b k)
    have det : Tendsto (fun j => (A (u j)).det) atTop (𝓝 (A v).det) :=
      (continuous_id.matrix_det.tendsto (A v)).comp hm
    have law (w : Sc) : volumeRatio (spatialMAForm θ w) θ (p y) =
        Real.sqrt ((A w).det / (spatialGram x b θ y).det) := by
      rw [gram_density θ _ (c.symm y) (e y), chart_gram_eq x b e he _ y (sub hy),
        chart_gram_eq x b e he θ y (sub hy)]
      rfl
    simp only [law]
    exact (det.div_const _).sqrt


end MMPCheck.Projective
end
