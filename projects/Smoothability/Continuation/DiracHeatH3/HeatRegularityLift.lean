import Continuation.DiracHeatH3.ResolventHeatFactor

/-!
# Heat bounds from regularity of the same resolvent power

`G` is a normed regularity space. An H³ completion can be used once its lift
and evaluation bounds are proved. It is not assumed to consist of smooth
sections. A bounded lift Q of the original R^p into G yields the same heat
operator in G and both bounds needed in Duhamel's argument. Constructing G, Q,
its faithful inclusion and its pointwise evaluation estimates is an explicit
geometric obligation.
-/

noncomputable section

namespace IndexTheory.SpinCIndex

variable {ι 𝕜 H G B : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]

/-- The regularity-space lift of heat, built by the actual shifted multiplier. -/
def resolventHeatLift (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (Q : H →L[𝕜] G) (p : ℕ) (t : ℝ) (ht : 0 < t) :
    H →L[𝕜] G := Q.comp (b.shiftedHeat rate hrate p t ht)

/-- The lifted heat has the same original Hilbert image, proved by factorization. -/
theorem resolventHeatLift_inclusion (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (R : H →L[𝕜] H)
    (hR : ∀ j, R (b j) = (((rate j + 1 : ℝ) : 𝕜)⁻¹) • b j)
    (J : G →L[𝕜] H) (Q : H →L[𝕜] G) (p : ℕ) (hQ : J.comp Q = R ^ p)
    (t : ℝ) (ht : 0 < t) (u : H) :
    J (resolventHeatLift b rate hrate Q p t ht u) =
      b.spectralHeat rate hrate t.toNNReal u := by
  have hh := congrArg (fun T : H →L[𝕜] H => T u)
    (b.resolvent_pow_comp_shiftedHeat rate hrate R hR p t ht)
  change (R ^ p) (b.shiftedHeat rate hrate p t ht u) = _ at hh
  rw [← hQ] at hh
  exact hh

/-- The small-time pointwise bound uses the norm of actual evaluation on G.
Taking p=2 gives t^(-2); smoothness of elements of G is not assumed. -/
theorem norm_evaluate_resolventHeatLift_smallTime
    (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (Q : H →L[𝕜] G) (ev : G →L[𝕜] B) (p : ℕ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (u : H) :
    ‖ev (resolventHeatLift b rate hrate Q p t ht u)‖ ≤
      (‖ev‖ * ‖Q‖ * (Real.exp 1 * (p.factorial : ℝ) * (2 : ℝ) ^ p) / t ^ p) * ‖u‖ := by
  have hh := (b.shiftedHeat rate hrate p t ht).le_of_opNorm_le
    (b.shiftedHeat_smallTime_norm_le rate hrate p t ht ht1) u
  calc
    _ ≤ ‖ev‖ * ‖Q (b.shiftedHeat rate hrate p t ht u)‖ := ev.le_opNorm _
    _ ≤ ‖ev‖ * (‖Q‖ * ‖b.shiftedHeat rate hrate p t ht u‖) :=
      mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖ev‖ * (‖Q‖ *
        ((Real.exp 1 * (p.factorial : ℝ) * (2 : ℝ) ^ p / t ^ p) * ‖u‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- The same lifted heat on an original graph input can instead be represented
by applying the original resolvent-regularity lift to a Hilbert contraction.
The faithful inclusion prevents replacing the regularity representative. -/
theorem resolventHeatLift_eq_of_graph_input
    (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[𝕜] H) (hR : ∀ j, R (b j) = (((rate j + 1 : ℝ) : 𝕜)⁻¹) • b j)
    (J : G →L[𝕜] H) (hJ : Function.Injective J) (Q : H →L[𝕜] G)
    (p : ℕ) (hQ : J.comp Q = R ^ p) (t : ℝ) (ht : 0 < t)
    (u w : H) (hw : (R ^ p) w = u) :
    resolventHeatLift b rate hrate Q p t ht u = Q (b.spectralHeat rate hrate t.toNNReal w) := by
  have hcomm : Commute R (b.spectralHeat rate hrate t.toNNReal) := by
    change R.comp _ = (b.spectralHeat rate hrate t.toNNReal).comp R
    apply b.continuousLinearMap_ext
    intro j
    simp only [ContinuousLinearMap.comp_apply, b.spectralHeat_apply_basis, hR,
      map_smul, smul_smul]
    rw [mul_comm]
  apply hJ
  rw [resolventHeatLift_inclusion b rate hrate R hR J Q p hQ t ht]
  have he : J (Q (b.spectralHeat rate hrate t.toNNReal w)) =
      (R ^ p) (b.spectralHeat rate hrate t.toNNReal w) :=
    congrArg (fun T : H →L[𝕜] H => T (b.spectralHeat rate hrate t.toNNReal w)) hQ
  rw [he]
  have hc := congrArg (fun T : H →L[𝕜] H => T w) (hcomm.pow_left p).eq
  change (R ^ p) (b.spectralHeat rate hrate t.toNNReal w) =
    b.spectralHeat rate hrate t.toNNReal ((R ^ p) w) at hc
  rw [hc, hw]

/-- The original graph input yields a time-independent pointwise estimate,
complementing the singular small-time bound in the Duhamel split. -/
theorem norm_evaluate_resolventHeatLift_of_graph_input
    (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[𝕜] H) (hR : ∀ j, R (b j) = (((rate j + 1 : ℝ) : 𝕜)⁻¹) • b j)
    (J : G →L[𝕜] H) (hJ : Function.Injective J) (Q : H →L[𝕜] G)
    (ev : G →L[𝕜] B) (p : ℕ) (hQ : J.comp Q = R ^ p) (t : ℝ) (ht : 0 < t)
    (u w : H) (hw : (R ^ p) w = u) :
    ‖ev (resolventHeatLift b rate hrate Q p t ht u)‖ ≤ (‖ev‖ * ‖Q‖) * ‖w‖ := by
  rw [resolventHeatLift_eq_of_graph_input b rate hrate R hR J hJ Q p hQ t ht u w hw]
  have hh := (b.spectralHeat rate hrate t.toNNReal).le_of_opNorm_le
    (b.spectralHeat_norm_le rate hrate t.toNNReal) w
  simp only [one_mul] at hh
  calc
    _ ≤ ‖ev‖ * ‖Q (b.spectralHeat rate hrate t.toNNReal w)‖ := ev.le_opNorm _
    _ ≤ ‖ev‖ * (‖Q‖ * ‖b.spectralHeat rate hrate t.toNNReal w‖) :=
      mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖ev‖ * (‖Q‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end IndexTheory.SpinCIndex
