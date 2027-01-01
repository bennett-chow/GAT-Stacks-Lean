import Continuation.SignatureRadialSection.Pullback
import Continuation.SignatureRadialSection.SectionDerivative

/-! The original spatial radial extension has zero covariant derivative at its center. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection
open CovariantDerivativeAlong Exponential NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

private theorem radialTransportSection_nabla_center_zero_of_norm_lt
    (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : TangentSpace I p) {X : TangentSpace I p} (hX : @norm E _ X < radialRadius (I := I) g p)
    (hη : MDiffAt (T% (radialTransportSection g p η₀)) p) :
    (LeviCivita (I := I) g).toFun (radialTransportSection g p η₀) p X = 0 := by
  classical
  set σ : Π x : M, TangentSpace I x := radialTransportSection (I := I) g p η₀ with hσ
  set γ : ℝ → M := fun s => expMap (I := I) g p (s • X) with hγ
  have hγ0 : γ 0 = p := by
    rw [hγ]
    exact radialCurve_zero (I := I) g p X
  have hvel : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X := by
    rw [hγ]
    exact radialCurve_velocity (I := I) g p X
  have hγ2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 := by
    rw [hγ]
    have h0 : @norm E _ ((0 : ℝ) • X) < expMapC2Radius (I := I) g p := by
      change ‖(0 : ℝ) • (show E from X)‖ < expMapC2Radius g p
      rw [zero_smul, norm_zero]
      exact expMapC2Radius_pos (I := I) g p
    exact radialCurve_contMDiffAt2 (I := I) g p (X : E) 0 h0
  have hσ_at : MDiffAt (T% σ) (γ 0) := by
    rw [hγ0]
    simpa [hσ] using hη
  have hagree : (fun s => σ (γ s)) =ᶠ[𝓝 (0 : ℝ)] (fun s => σ (γ s)) := by rfl
  have hpar : covDerivAlong (I := I) g γ (fun s => σ (γ s)) 0 = 0 := by
    have heq : (fun s => σ (γ s)) =ᶠ[𝓝 (0 : ℝ)]
        (radialParallelTransportSection (I := I) g p hX η₀) := by
      have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs
      have hp := radialTransportSection_pullback_eq (I := I) g p η₀ hX hs
      rw [hσ, hγ]
      exact hp
    rw [covDerivAlong_congr_of_eventuallyEq (I := I) g γ heq]
    exact radialParallelTransportSection_covDerivAlong (I := I) g p hX η₀ ⟨by norm_num, by norm_num⟩
  have hbridge := covDerivAlong_eq_leviCivita_of_eventuallyEq (I := I) g γ 0
    (hγ2.of_le (by norm_num)) hσ_at hagree
  have hmain : (LeviCivita (I := I) g).toFun σ (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = 0 := by
    rw [← hbridge]
    exact hpar
  have hfinal : (LeviCivita (I := I) g).toFun σ p X = 0 := by
    rw [hvel] at hmain
    rw [hγ0] at hmain
    exact hmain
  exact hfinal

theorem radialTransportSection_nabla_center_zero (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ X : TangentSpace I p)
    (hη : MDiffAt (T% (radialTransportSection g p η₀)) p) :
    (LeviCivita (I := I) g).toFun (radialTransportSection g p η₀) p X = 0 := by
  let w : E := X
  let d : ℝ := radialRadius (I := I) g p / (2 * (@norm E _ X + 1))
  have hd_pos : 0 < d := by
    dsimp [d]
    exact div_pos (radialRadius_pos (I := I) g p) (by
      change 0 < 2 * (‖w‖ + 1)
      positivity)
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hsmall : @norm E _ (d • X) < radialRadius (I := I) g p := by
    change ‖d • w‖ < radialRadius g p
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos]
    have hden : (@norm E _ X + 1 : ℝ) ≠ 0 := by
      change (‖w‖ + 1 : ℝ) ≠ 0
      positivity
    have hd1 : d * (@norm E _ X + 1) = radialRadius (I := I) g p / 2 := by
      dsimp [d]
      field_simp [hden]
    have hlt : d * @norm E _ X < radialRadius (I := I) g p / 2 := by
      rw [← hd1]
      exact mul_lt_mul_of_pos_left (by linarith) hd_pos
    linarith [radialRadius_pos (I := I) g p]
  have hzero := radialTransportSection_nabla_center_zero_of_norm_lt
    (I := I) g p η₀ hsmall hη
  have hlin : (LeviCivita (I := I) g).toFun
      (radialTransportSection g p η₀) p (d • X) =
      d • (LeviCivita (I := I) g).toFun
        (radialTransportSection g p η₀) p X := by
    exact map_smul _ d X
  have hd_zero : d • (LeviCivita (I := I) g).toFun
      (radialTransportSection g p η₀) p X = 0 := by
    rw [← hlin]
    exact hzero
  exact (smul_eq_zero.mp hd_zero).resolve_left hd_ne

end DifferentialGeometry.Geometry.Riemannian.Variation
