import IndexTheory.Analysis.OddSignatureC1TraceForm3

/-!
# `c₁ = 0` for the odd signature heat trace in dimension three (unconditional)

The third radial jet `∇_X(Δ U₀ a)(p) = c·a - ⅓ D_T a`, `T = Σ_i (∇_{e_i} R)(e_i, X)`
(`covariantDerivative_laplacian_leadingRadial_structure`), written in `⋆`-coordinates of a
positive orthonormal frame, has the scalar-plus-derivation form; the `ε`-contraction of the
frame components of `T` vanishes by the algebraic curvature symmetries (pair symmetry, both
skew-symmetries and the first Bianchi identity) of `R` along the radial frame, differentiated
at the centre. This discharges the structural hypothesis of the `c₁` trace, giving the
basis-free identity `Σ_i b.coord i ((d⋆β_i)(p)) = 0` unconditionally.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory
open IndexTheory.HeatTraceC1

/-! ### Algebra: the derivation trace only sees the `ε`-contraction -/

section Algebra
open Matrix

theorem sum_trace_wedgeStar_derivationMatrix (t : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ k, (wedgeStarMatrix k * derivationMatrix (t k)).trace =
      -∑ k, ∑ a, ∑ d, eps3 k a d * t k a d := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, wedgeStarMatrix, derivationMatrix,
    Matrix.of_apply, Fin.sum_univ_three, eps3]
  norm_num
  ring

/-- **Core trace identity, `ε`-form:** scalar plus symmetric plus a derivation whose frame
components have vanishing `ε`-contraction. -/
theorem sum_trace_wedgeStar_eq_zero_of_eps (c : Fin 3 → ℝ) (S : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hS : ∀ k, (S k)ᵀ = S k) (κ : ℝ) (t : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (ht : ∑ k, ∑ a, ∑ d, eps3 k a d * t k a d = 0) :
    ∑ k, (wedgeStarMatrix k *
      (c k • (1 : Matrix (Fin 3) (Fin 3) ℝ) + S k + κ • derivationMatrix (t k))).trace = 0 := by
  have hsplit : ∀ k, (wedgeStarMatrix k *
      (c k • (1 : Matrix (Fin 3) (Fin 3) ℝ) + S k + κ • derivationMatrix (t k))).trace =
      c k * (wedgeStarMatrix k).trace + (wedgeStarMatrix k * S k).trace +
        κ * (wedgeStarMatrix k * derivationMatrix (t k)).trace := by
    intro k
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul]
  simp_rw [hsplit, trace_wedgeStarMatrix,
    trace_mul_eq_zero_of_skew_of_symm (wedgeStarMatrix_transpose _) (hS _), mul_zero, zero_add]
  rw [← Finset.mul_sum, sum_trace_wedgeStar_derivationMatrix, ht, neg_zero, mul_zero]

end Algebra

/-! ### The `ε`-contraction of the curvature jet vanishes -/

section CurvatureJet
open Matrix ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The first covariant jet at the centre of the curvature applied to radially parallel fields,
`(∇_X R)(Y, Z) w` (same definition as `radialVectorCurvatureJet` of `RadialTransportThirdJet`). -/
def curvatureJetVec (g : SmoothRiemannianMetric I M) (p : M)
    (X Y Z w : TangentSpace I p) : TangentSpace I p :=
  LeviCivita g (fun y => riemannOp (LeviCivita g) y (radialTransportSection g p Y y)
    (radialTransportSection g p Z y) (radialTransportSection g p w y)) p X

private theorem eta_radial_smooth (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    ContMDiffAt I I.tangent ∞ (T% (radialTransportSection g p v)) p := by
  obtain ⟨U, hU, _, hs⟩ := radialTransportSection_contMDiffOn g p v
  exact hs.contMDiffAt hU

private theorem eta_curv_field_cmdiff (g : SmoothRiemannianMetric I M) (p : M)
    (Y Z w : TangentSpace I p) :
    ContMDiffAt I I.tangent ∞ (T% (fun y => riemannOp (LeviCivita g) y
      (radialTransportSection g p Y y) (radialTransportSection g p Z y)
        (radialTransportSection g p w y))) p := by
  let : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  exact (((riemannOp_section_contMDiff g p).clm_bundle_apply
    (eta_radial_smooth g p Y)).clm_bundle_apply (eta_radial_smooth g p Z)).clm_bundle_apply
      (eta_radial_smooth g p w)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem eta_inner_cmdiff (g : SmoothRiemannianMetric I M)
    {X Y : (q : M) → TangentSpace I q} {x : M}
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (T% X) x)
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (T% Y) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y : M => g.inner y (X y) (Y y)) x := by
  have hg : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (g.inner y)) x :=
    g.contMDiff.contMDiffAt
  have htotal : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y : M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (g.inner y (X y) (Y y))) x :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) hg hX hY
  rw [contMDiffAt_totalSpace] at htotal
  exact htotal.2

/-- The curvature jet paired with a vector is the derivative of the radial curvature
coefficient. -/
theorem inner_curvatureJetVec (g : SmoothRiemannianMetric I M) (p : M)
    (W Y Z w u : TangentSpace I p) :
    g.inner p (curvatureJetVec g p W Y Z w) u =
      mvfderiv I (fun y => g.inner y (riemannOp (LeviCivita g) y (radialTransportSection g p Y y)
        (radialTransportSection g p Z y) (radialTransportSection g p w y))
          (radialTransportSection g p u y)) p W := by
  have hσ := (eta_curv_field_cmdiff g p Y Z w).mdifferentiableAt (by simp)
  have hτ := (eta_radial_smooth g p u).mdifferentiableAt (by simp)
  have hmc := LeviCivita_isMetricCompatible g hσ hτ (Set.mem_univ p) W
  have hz : LeviCivita g (radialTransportSection g p u) p W = 0 :=
    radialTransportSection_nabla_center_zero g p u W hτ
  have hc : radialTransportSection g p u p = u :=
    radialTransportSection_center g p u (0 : TangentSpace I p)
      (by simpa only [norm_zero] using radialRadius_pos g p)
  change _ = mfderiv I 𝓘(ℝ, ℝ) _ p W
  rw [hmc, hz, _root_.map_zero, add_zero, hc]
  rfl

/-- Pointwise: the `ε`-contraction of `⟨R(X, V_k) V_a, V_d⟩` over `(k, a, d)` vanishes. -/
theorem sum_eps3_inner_riemannOp (g : SmoothRiemannianMetric I M) (y : M)
    (X : TangentSpace I y) (V : Fin 3 → TangentSpace I y) :
    ∑ k, ∑ a, ∑ d, eps3 k a d * g.inner y (riemannOp (LeviCivita g) y X (V k) (V a)) (V d) = 0 := by
  have hvec (A B C D : TangentSpace I y) : vec4 A B C D = ![A, B, C, D] := by
    funext z; fin_cases z <;> rfl
  have hR : ∀ A B C D : TangentSpace I y,
      g.inner y (riemannOp (LeviCivita g) y A B C) D = metricRm04At g y ![A, B, C, D] := by
    intro A B C D
    rw [← hvec, PDE.RicciFlow.metricRm04At_inner]
    rfl
  have hin (A B C D : TangentSpace I y) :
      metricRm04At g y ![B, A, C, D] = -metricRm04At g y ![A, B, C, D] := by
    simpa only [metricRm04_apply, hvec] using
      rm04InputSkewAt_of_leviCivita_realizes g (metricRm04 g)
        (metricCurvatureSections g).rm04Realizes A B C D
  have hout (A B C D : TangentSpace I y) :
      metricRm04At g y ![A, B, C, D] = -metricRm04At g y ![A, B, D, C] := by
    simpa only [metricRm04_apply, hvec] using
      rm04OutputSkewAt_of_leviCivita_realizes g (metricRm04 g)
        (metricCurvatureSections g).rm04Realizes A B C D
  have hpair (A B C D : TangentSpace I y) :
      metricRm04At g y ![A, B, C, D] = metricRm04At g y ![C, D, A, B] := by
    simpa only [metricRm04_apply, hvec] using
      rm04PairSymmAt_of_leviCivita_realizes g (metricRm04 g)
        (metricCurvatureSections g).rm04Realizes A B C D
  have hbi (A B C D : TangentSpace I y) :
      metricRm04At g y ![A, B, C, D] + metricRm04At g y ![B, C, A, D] +
        metricRm04At g y ![C, A, B, D] = 0 := by
    simpa only [metricRm04_apply, hvec] using
      firstBianchiAt_of_leviCivita_realizes g (metricRm04 g)
        (metricCurvatureSections g).rm04Realizes A B C D
  simp only [hR]
  have h1 := hpair X (V 0) (V 1) (V 2)
  have h2 := hbi (V 1) (V 2) X (V 0)
  have h3 := hin X (V 2) (V 1) (V 0)
  have h4 := hout X (V 2) (V 1) (V 0)
  have h5 := hout X (V 0) (V 1) (V 2)
  have h6 := hout X (V 1) (V 2) (V 0)
  have h7 := hout X (V 2) (V 0) (V 1)
  have d0 := hout X (V 0) (V 0) (V 0)
  simp only [Fin.sum_univ_three, eps3]
  norm_num
  linarith

omit [FiniteDimensional ℝ E] in
private theorem eta_sum3_apply (L : Fin 3 → Fin 3 → Fin 3 → (E →L[ℝ] ℝ))
    (w : Fin 3 → Fin 3 → Fin 3 → ℝ) (x : E) :
    (∑ k, ∑ a, ∑ d, w k a d • L k a d) x = ∑ k, ∑ a, ∑ d, w k a d * L k a d x := by
  simp [Fin.sum_univ_three]

/-- A linear identity among scalar functions passes to their derivatives at the centre. -/
private theorem eta_mvfderiv_lin3 (g : SmoothRiemannianMetric I M) (p : M)
    (f : Fin 3 → Fin 3 → Fin 3 → M → ℝ) (w : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hf : ∀ k a d, MDifferentiableAt I 𝓘(ℝ, ℝ) (f k a d) p)
    (h0 : ∀ y, ∑ k, ∑ a, ∑ d, w k a d * f k a d y = 0) (X : TangentSpace I p) :
    ∑ k, ∑ a, ∑ d, w k a d * mvfderiv I (f k a d) p X = 0 := by
  have hex : ∀ k a d, ∃ L : E →L[ℝ] ℝ,
      HasFDerivAt (fun z : E => f k a d (expMap g p z)) L 0 ∧
        ∀ Y : TangentSpace I p, L Y = mvfderiv I (f k a d) p Y :=
    fun k a d => exists_hasFDerivAt_expMap_eq_mvfderiv g (hf k a d)
  choose L hL hLeq using hex
  have hsum : HasFDerivAt (fun z : E => ∑ k, ∑ a, ∑ d, w k a d * f k a d (expMap g p z))
      (∑ k, ∑ a, ∑ d, w k a d • L k a d) 0 :=
    HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum
      fun d _ => (hL k a d).const_mul (w k a d)
  have hzero : (fun z : E => ∑ k, ∑ a, ∑ d, w k a d * f k a d (expMap g p z)) = fun _ => 0 :=
    funext fun z => h0 _
  rw [hzero] at hsum
  have huniq := hsum.unique (hasFDerivAt_const (0 : ℝ) (0 : E))
  have hX := congrArg (fun L' : E →L[ℝ] ℝ => L' X) huniq
  have h1 := eta_sum3_apply L w X
  simp only [hLeq] at h1
  rw [← h1]
  exact hX

/-- **The `ε`-contraction of `Σ_i (∇_{e_i}R)(e_i, ·)` vanishes** in any frame `b` of `T_p`
(first Bianchi identity and the curvature symmetries along the radial frame). -/
theorem sum_eps3_curvatureJetVec (g : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I p)) :
    ∑ k, ∑ a, ∑ d, eps3 k a d *
      ∑ i, g.inner p (curvatureJetVec g p (b i) (b i) (b k) (b a)) (b d) = 0 := by
  let f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → M → ℝ := fun i k a d y =>
    g.inner y (riemannOp (LeviCivita g) y (radialTransportSection g p (b i) y)
      (radialTransportSection g p (b k) y) (radialTransportSection g p (b a) y))
        (radialTransportSection g p (b d) y)
  have hf : ∀ i k a d, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i k a d) p := fun i k a d =>
    (eta_inner_cmdiff g (eta_curv_field_cmdiff g p (b i) (b k) (b a))
      (eta_radial_smooth g p (b d))).mdifferentiableAt (by simp)
  have hjet : ∀ i k a d, g.inner p (curvatureJetVec g p (b i) (b i) (b k) (b a)) (b d) =
      mvfderiv I (f i k a d) p (b i) := fun i k a d =>
    inner_curvatureJetVec g p (b i) (b i) (b k) (b a) (b d)
  have hi : ∀ i, ∑ k, ∑ a, ∑ d, eps3 k a d * mvfderiv I (f i k a d) p (b i) = 0 := fun i =>
    eta_mvfderiv_lin3 g p (f i) (fun k a d => eps3 k a d) (hf i)
      (fun y => sum_eps3_inner_riemannOp g y _ (fun r => radialTransportSection g p (b r) y)) (b i)
  simp only [hjet, Finset.mul_sum]
  rw [show (∑ k, ∑ a, ∑ d, ∑ i, eps3 k a d * mvfderiv I (f i k a d) p (b i)) =
      ∑ i, ∑ k, ∑ a, ∑ d, eps3 k a d * mvfderiv I (f i k a d) p (b i) by
    simp only [Fin.sum_univ_three]; ring]
  simp only [hi, Finset.sum_const_zero]

end CurvatureJet

/-! ### The structure of the jet in `⋆`-coordinates, and the unconditional trace identity -/

section Unconditional
open Matrix ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem eta_on_expand (g : SmoothRiemannianMetric I M) {p : M}
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0) (w : TangentSpace I p) :
    w = ∑ d, g.inner p w (b d) • b d := by
  have hrep : ∀ d, g.inner p w (b d) = b.repr w d := by
    intro d
    have hφ : g.inner p w (b d) = ((g.inner p).flip (b d)) w := rfl
    rw [hφ]
    conv_lhs => rw [← b.sum_repr w]
    rw [_root_.map_sum]
    simp only [_root_.map_smul, ContinuousLinearMap.flip_apply, hON, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hrep]
  exact (b.sum_repr w).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem eta_twoForm_left {p : M} (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin 3 → ℝ) (w : TangentSpace I p) :
    a ![∑ d, x d • b d, w] = ∑ d, x d * a ![b d, w] := by
  have hadd : ∀ u v : TangentSpace I p, a ![u + v, w] = a ![u, w] + a ![v, w] := by
    intro u v
    have h := a.map_update_add ![u, w] 0 u v
    have e1 : Function.update ![u, w] 0 (u + v) = ![u + v, w] := by
      funext j; fin_cases j <;> simp
    have e2 : Function.update ![u, w] 0 u = ![u, w] := by
      funext j; fin_cases j <;> simp
    have e3 : Function.update ![u, w] 0 v = ![v, w] := by
      funext j; fin_cases j <;> simp
    rw [e1, e2, e3] at h
    exact h
  have hsmul : ∀ (r : ℝ) (u : TangentSpace I p), a ![r • u, w] = r * a ![u, w] := by
    intro r u
    have h := a.map_update_smul ![u, w] 0 r u
    have e1 : Function.update ![u, w] 0 (r • u) = ![r • u, w] := by
      funext j; fin_cases j <;> simp
    have e2 : Function.update ![u, w] 0 u = ![u, w] := by
      funext j; fin_cases j <;> simp
    rw [e1, e2, smul_eq_mul] at h
    exact h
  simp only [Fin.sum_univ_three, hadd, hsmul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem eta_twoForm_right {p : M} (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin 3 → ℝ) (w : TangentSpace I p) :
    a ![w, ∑ d, x d • b d] = ∑ d, x d * a ![w, b d] := by
  have hsw : ∀ u v : TangentSpace I p, a ![u, v] = -a ![v, u] := by
    intro u v
    have h := a.map_swap (v := ![v, u]) (i := (0 : Fin 2)) (j := 1) (by decide)
    have hv : (![v, u] ∘ Equiv.swap 0 1) = ![u, v] := by
      funext j; fin_cases j <;> rfl
    rw [hv] at h
    exact h
  rw [hsw, eta_twoForm_left b a x w, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hsw w (b d)]
  ring

/-- The frame components `T_{k,m,d} = ⟨Σ_i (∇_{b_i}R)(b_i, b_k) b_m, b_d⟩`. -/
def curvatureJetMatrix (g : SmoothRiemannianMetric I M) {p : M}
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I p)) (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun m d => ∑ i, g.inner p (curvatureJetVec g p (b i) (b i) (b k) (b m)) (b d)

/-- **Structure of `∇_{b_k}(Δ U₀ a)(p)` in `⋆`-coordinates** (dimension three): a scalar plus
`-⅓` times the derivation by the curvature-jet matrix. -/
theorem starCoord_nabla_rawLap_radialHeatLeadingSection (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (p : M) (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hZ : ∀ (X : TangentSpace I p) (e : Fin (Module.finrank ℝ E) → TangentSpace I p),
      (∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) →
      ∃ c : ℝ, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 2 → TangentSpace I p),
        (LeviCivita g).alternating 2 (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (fun y => (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ •
            radialTransportAlternatingSection g p a y)) p X u =
          c * a u + (1 / 3 : ℝ) * ∑ i, ∑ j,
            a (Function.update u j (curvatureJetVec g p (e i) (e i) X (u j)))) (k : Fin 3) :
    ∃ c : ℝ, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (c' : Fin 3),
      starCoord (⇑b) ((LeviCivita g).alternating 2 (rawBundleConnLap g
        ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a)) p (b k)) c' =
        ∑ e, (c • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (-1 / 3 : ℝ) • derivationMatrix (curvatureJetMatrix g b k)) c' e * starCoord (⇑b) a e := by
  have hE : Module.finrank ℝ E = 3 := o.dimension_eq
  let e : Fin (Module.finrank ℝ E) → TangentSpace I p := fun i => b (Fin.cast hE i)
  have he : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    simp only [e, hON, Fin.cast_inj]
  obtain ⟨c, hc⟩ := hZ (b k) e he
  refine ⟨c, fun a c' => ?_⟩
  have hl : ∀ v w : TangentSpace I p, a ![v, w] = ∑ d, g.inner p v (b d) * a ![b d, w] := by
    intro v w
    conv_lhs => rw [eta_on_expand g b hON v]
    exact eta_twoForm_left b a _ w
  have hr : ∀ v w : TangentSpace I p, a ![w, v] = ∑ d, g.inner p v (b d) * a ![w, b d] := by
    intro v w
    conv_lhs => rw [eta_on_expand g b hON v]
    exact eta_twoForm_right b a _ w
  have hpair : ∀ x y : Fin 3,
      (LeviCivita g).alternating 2 (rawBundleConnLap g ((LeviCivita g).alternating 2)
        (radialHeatLeadingSection g p a)) p (b k) ![b x, b y] =
      c * a ![b x, b y] + (1 / 3 : ℝ) * ∑ i : Fin 3, ∑ d,
        (g.inner p (curvatureJetVec g p (b i) (b i) (b k) (b x)) (b d) * a ![b d, b y] +
          g.inner p (curvatureJetVec g p (b i) (b i) (b k) (b y)) (b d) *
            a ![b x, b d]) := by
    intro x y
    refine (hc a ![b x, b y]).trans ?_
    congr 2
    rw [← (finCongr hE).sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    have u0 : ∀ v : TangentSpace I p, Function.update ![b x, b y] 0 v = ![v, b y] := by
      intro v; funext j; fin_cases j <;> simp
    have u1 : ∀ v : TangentSpace I p, Function.update ![b x, b y] 1 v = ![b x, v] := by
      intro v; funext j; fin_cases j <;> simp
    rw [u0, u1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hl, hr, ← Finset.sum_add_distrib]
    rfl
  have hA : ∀ u v : Fin 3, a ![b u, b v] = ∑ e, eps3 u v e * starCoord (⇑b) a e :=
    apply_eq_sum_eps3_starCoord (⇑b) a
  change (1 / 2 : ℝ) * ∑ x, ∑ y, eps3 x y c' * (LeviCivita g).alternating 2 (rawBundleConnLap g
    ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a)) p (b k) ![b x, b y] = _
  simp only [hpair, hA]
  fin_cases c' <;>
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, derivationMatrix,
    curvatureJetMatrix, Matrix.of_apply, Fin.sum_univ_three, eps3, smul_eq_mul] <;>
  norm_num <;> ring

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem eta_sum_eps3_eq_trace'' (X : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ c, ∑ k, ∑ e, eps3 k e c * X k e c =
      ∑ k, (wedgeStarMatrix k * Matrix.of (X k)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, wedgeStarMatrix, Matrix.of_apply,
    Fin.sum_univ_three]
  ring

/-- **The `⋆`-trace of the first-coefficient jet vanishes** (unconditionally). -/
theorem sum_starCoord_firstJet_starBasis_eq_zero' (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (p : M) (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hZ : ∀ (X : TangentSpace I p) (e : Fin (Module.finrank ℝ E) → TangentSpace I p),
      (∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) →
      ∃ c : ℝ, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 2 → TangentSpace I p),
        (LeviCivita g).alternating 2 (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (fun y => (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ •
            radialTransportAlternatingSection g p a y)) p X u =
          c * a u + (1 / 3 : ℝ) * ∑ i, ∑ j,
            a (Function.update u j (curvatureJetVec g p (e i) (e i) X (u j)))) :
    ∑ c, ∑ k, ∑ e, eps3 k e c * starCoord (⇑b)
      ((LeviCivita g).alternating 2 (radialHeatFirstSection g p (starBasis b c)) p (b k)) e = 0 := by
  have hS := fun k => starCoord_nabla_rawLap_radialHeatLeadingSection g o p b hON hZ k
  choose cc hSeq using hS
  obtain ⟨UF, hUF, hpUF, _, hsF⟩ := radialHeatLeadingSection_laplacian_sub_potential_contMDiffOn g p
  let Lap : (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ :=
    fun a => rawBundleConnLap g ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a)
  let Wf : (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ :=
    fun a y => metricTwoFormCurvaturePotential g y (radialHeatLeadingSection g p a y)
  have hnab : ∀ (c k : Fin 3),
      (LeviCivita g).alternating 2 (radialHeatFirstSection g p (starBasis b c)) p (b k) =
        (1 / 2 : ℝ) • ((LeviCivita g).alternating 2 (Lap (starBasis b c)) p (b k) -
          (LeviCivita g).alternating 2 (Wf (starBasis b c)) p (b k)) := by
    intro c k
    have hF := ((hsF (starBasis b c)).contMDiffAt (hUF.mem_nhds hpUF)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hWd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
        (fun y => (⟨y, Wf (starBasis b c) y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
      ((metricTwoFormCurvaturePotential g).contMDiff.contMDiffAt.clm_bundle_apply
        (radialHeatLeadingSection_contMDiffAt g p (starBasis b c))).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hadd := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.add
      (s := Set.univ) hF hWd
    have hsum : (radialHeatFirstSource g p (starBasis b c) + Wf (starBasis b c)) =
        Lap (starBasis b c) := by
      funext y
      simp only [Pi.add_apply, radialHeatFirstSource, Lap, Wf, sub_add_cancel]
    have hadd' : (LeviCivita g).alternating 2 (Lap (starBasis b c)) p =
        (LeviCivita g).alternating 2 (radialHeatFirstSource g p (starBasis b c)) p +
          (LeviCivita g).alternating 2 (Wf (starBasis b c)) p := by
      rw [← hsum]
      exact hadd
    rw [radialHeatFirstSection_nabla_center, hadd']
    simp only [_root_.add_apply, add_sub_cancel_right]
  have hcoord : ∀ c k e, starCoord (⇑b)
      ((LeviCivita g).alternating 2 (radialHeatFirstSection g p (starBasis b c)) p (b k)) e =
      (1 / 2 : ℝ) * ((cc k • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (-1 / 3 : ℝ) • derivationMatrix (curvatureJetMatrix g b k)) e c -
        starCoord (⇑b) ((LeviCivita g).alternating 2 (Wf (starBasis b c)) p (b k)) e) := by
    intro c k e
    rw [hnab, starCoord_smul, sub_eq_add_neg, starCoord_add, ← neg_one_smul ℝ,
      starCoord_smul, hSeq k (starBasis b c) e]
    simp only [starCoord_starBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  simp only [hcoord]
  rw [eta_sum_eps3_eq_trace'']
  let SW : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k => Matrix.of fun e c =>
    starCoord (⇑b) ((LeviCivita g).alternating 2 (Wf (starBasis b c)) p (b k)) e
  have hSW : ∀ k, (SW k)ᵀ = SW k := by
    intro k
    ext e c
    exact (starCoord_nabla_potential_symm g p b hON (b k) e c).symm
  have ht : ∑ k, ∑ a, ∑ d, eps3 k a d * curvatureJetMatrix g b k a d = 0 :=
    sum_eps3_curvatureJetVec g p b
  have hcore := sum_trace_wedgeStar_eq_zero_of_eps (fun _ => 0)
    (fun k => (1 / 2 : ℝ) • (cc k • (1 : Matrix (Fin 3) (Fin 3) ℝ) - SW k))
    (fun k => by rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hSW])
    ((1 / 2 : ℝ) * (-1 / 3 : ℝ)) (curvatureJetMatrix g b) ht
  rw [← hcore]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  ext e c
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, zero_smul,
    zero_add, smul_eq_mul, SW]
  ring

/-- **`c₁ = 0`, given the third radial jet `hZ`** (the statement of
`covariantDerivative_laplacian_leadingRadial_structure` for two-forms, here a hypothesis). On an
oriented Riemannian three-manifold, for every point `p`,
every basis `b` of two-covectors at `p` and every family of global two-forms `β i` with the germs
of the first radial heat coefficients `U₁ (b i)` at `p`, `Σ_i b.coord i ((d⋆β_i)(p)) = 0`. -/
theorem sum_coord_dStar3_radialHeatCoefficient_one3_of_thirdJet
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (hZ : ∀ (p : M) (X : TangentSpace I p) (e : Fin (Module.finrank ℝ E) → TangentSpace I p),
      (∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) →
      ∃ c : ℝ, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 2 → TangentSpace I p),
        (LeviCivita g).alternating 2 (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (fun y => (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ •
            radialTransportAlternatingSection g p a y)) p X u =
          c * a u + (1 / 3 : ℝ) * ∑ i, ∑ j,
            a (Function.update u j (curvatureJetVec g p (e i) (e i) X (u j)))) :
    ∀ p : M,
      ∀ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))) ℝ
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
      (β : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)) → DifferentialForm I M 2),
      (∀ i, ∀ᶠ y in 𝓝 p, β i y = radialHeatCoefficientSection g p 1 (b i) y) →
      ∑ i, b.coord i (Analysis.dStar3 g o (β i) p) = 0 := by
  intro p b β hβ
  obtain ⟨b₀, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o p (by norm_num)
  have hvol : metricVolumeFormAt g o p ![b₀ 0, b₀ 1, b₀ 2] = 1 := by
    have h := metricVolumeFormAt_apply_basis g o p b₀ hON hpos
    have hb : (⇑b₀ : Fin 3 → TangentSpace I p) = ![b₀ 0, b₀ 1, b₀ 2] := by
      funext r; fin_cases r <;> rfl
    rwa [hb] at h
  let T := dStarFirstJetEnd g b₀
  have hT : ∀ i, Analysis.dStar3 g o (β i) p = T (b i) := fun i =>
    dStar3_eq_dStarFirstJetEnd g o p b₀ hON hvol (b i) (β i) (hβ i)
  simp only [hT]
  rw [sum_coord_apply_eq_trace, ← sum_coord_apply_eq_trace (starBasisBasis b₀)]
  simp only [starBasisBasis_apply, Module.Basis.coord_apply, starBasisBasis_repr]
  have h := sum_starCoord_firstJet_starBasis_eq_zero' g o p b₀ hON (hZ p)
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact starCoord_sum_smul_starBasis b₀ _ c

end Unconditional

end IndexTheory
