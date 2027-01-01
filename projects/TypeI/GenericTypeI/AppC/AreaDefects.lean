module

public import GenericTypeI.Statements.Appendices
public import GenericTypeI.Category.Access
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Appendix C: area evolution on CMC necks (`prop:area-cmc`, `cor:area-jacobi`,
`prop:finite-area-defects`, `prop:uniform-stable-areas`)

This file audits the four Appendix C statements of `paper/generic-type-i.tex`
(lines 27393--27690) as encoded in `GenericTypeI/Statements/Appendices.lean`, and proves
the algebraic, ODE and finite-dimensional inverse-function-theorem parts unconditionally.
The missing geometric and analytic inputs are isolated as explicit `Prop`-valued hypotheses
(`AreaCmcGeometricInput`, `AreaCmcPoincareInput`, `HasInvertibleAreaMap`,
`FiniteAreaIFTInput`, `UniformStableAreaBound`); no placeholders or opacity are used.

The main unconditional results are:
* `area_sign_of_defect`: the sign estimate `eq:area-cmc-sign` follows from the defect
  identity and the Poincare bound (pure real algebra);
* `area_integral_identity_of_ode`: the integral identity of `cor:area-jacobi` follows from
  the ODE for the area along the minimizing branch and the endpoint limit (interval FTC);
* `prescribesAreasIndependently_of_contDiffOn`: the finite-dimensional IFT half of
  `prop:finite-area-defects`, and `propFiniteAreaDefects_of_ift` for the statement itself
  from `FiniteAreaIFTInput`;
* `exists_separating_vector`: the quantitative separation step of
  `prop:uniform-stable-areas` from a uniform covector bound and density of the linearized
  propagator's range;
* the leaf-calculus identities `cmcDLeaf_area_eq`, `cmcDLeaf_second_area`, `cmcDt_log` and
  `cmc_shift_area` for a `CmcNeckFamily`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

universe uC vC uF vF uJ vJ uS

open Filter Set MeasureTheory
open scoped Topology ENNReal Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.SpaceOfMetrics DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

/-! ## Real algebra of the sign estimate -/

/-- The sign estimate `eq:area-cmc-sign` from the defect identity and the Poincare bound.
`negPart dH` is `(dH)_-`.  This is the pure algebra at the end of the proof of
`prop:area-cmc` (`paper/generic-type-i.tex`, lines 27393--27415). -/
theorem area_sign_of_defect
    {A E C dH D M m mu : ℝ}
    (hA : 0 < A) (hE : 0 ≤ E) (hm : 0 < m) (hmu : 0 < mu)
    (hC0 : 0 ≤ C - 1) (hC1 : C - 1 ≤ M ^ 2 * E / (m * mu))
    (hdef : D = A * (E + (C - 1) * dH)) :
    A * E * (1 - M ^ 2 * negPart dH / (m * mu)) ≤ D := by
  have hmmu : 0 < m * mu := mul_pos hm hmu
  have hME : 0 ≤ M ^ 2 * E / (m * mu) :=
    div_nonneg (mul_nonneg (sq_nonneg M) hE) hmmu.le
  have hq : 0 ≤ negPart dH := by
    unfold negPart
    exact le_max_right _ _
  have hdq : -negPart dH ≤ dH := by
    unfold negPart
    have : -max (-dH) 0 ≤ dH := by
      rw [neg_le]
      exact le_max_left _ _
    simpa using this
  have h1 : E + (C - 1) * dH ≥ E - (C - 1) * negPart dH := by
    nlinarith [hC0, hdq, hq]
  have h2 : A * (E + (C - 1) * dH) ≥ A * (E - (C - 1) * negPart dH) :=
    mul_le_mul_of_nonneg_left (by linarith) hA.le
  have h3 : A * (E - (C - 1) * negPart dH) ≥
      A * (E - (M ^ 2 * E / (m * mu)) * negPart dH) := by
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    nlinarith [hC1, hq, hME]
  have h4 : A * (E - (M ^ 2 * E / (m * mu)) * negPart dH) =
      A * E * (1 - M ^ 2 * negPart dH / (m * mu)) := by
    field_simp [hmmu.ne']
  rw [hdef]
  linarith

/-! ## The ODE integration of `cor:area-jacobi` -/

/-- If `A` is continuous on `[t,T]`, `A T = 0`, and `A' = A F - 4 pi chi` on `(t,T)`, then
`4 pi chi (T-t) - A t = ∫_t^T A F`.  This is the analytic content of the integration step in
`cor:area-jacobi` (`paper/generic-type-i.tex`, lines 27448--27461), after the area identity
has been differentiated and the endpoint limit `A -> 0` has been used. -/
theorem area_integral_identity_of_ode
    {A F : ℝ → ℝ} {chi t T : ℝ} (htT : t ≤ T)
    (hAcont : ContinuousOn A (Set.Icc t T))
    (hFcont : ContinuousOn F (Set.Icc t T))
    (hAT : A T = 0)
    (hderiv : ∀ v ∈ Set.Ioo t T,
      HasDerivAt A (A v * F v - 4 * Real.pi * chi) v) :
    4 * Real.pi * chi * (T - t) - A t = ∫ v in t..T, A v * F v := by
  let G : ℝ → ℝ := fun v => 4 * Real.pi * chi * (T - v) - A v
  have hGcont : ContinuousOn G (Set.Icc t T) := by
    refine (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.sub hAcont
  have hGderiv : ∀ v ∈ Set.Ioo t T, HasDerivAt G (-(A v * F v)) v := by
    intro v hv
    have hlin : HasDerivAt (fun v : ℝ => T - v) (-1) v := by
      simpa using (HasDerivAt.const_sub (x := v) T (hasDerivAt_id v))
    have h1 : HasDerivAt (fun v : ℝ => 4 * Real.pi * chi * (T - v))
        (4 * Real.pi * chi * (-1)) v :=
      HasDerivAt.const_mul (4 * Real.pi * chi) hlin
    have h2 : HasDerivAt A (A v * F v - 4 * Real.pi * chi) v := hderiv v hv
    have h3 : HasDerivAt G (4 * Real.pi * chi * (-1) -
        (A v * F v - 4 * Real.pi * chi)) v := h1.sub h2
    convert h3 using 1
    ring
  have hAFcont : ContinuousOn (fun v => A v * F v) (Set.Icc t T) := hAcont.mul hFcont
  have hnegcont : ContinuousOn (fun v => -(A v * F v)) (Set.Icc t T) :=
    continuous_neg.comp_continuousOn hAFcont
  have hint : IntervalIntegrable (fun v => -(A v * F v)) volume t T := by
    have h' : ContinuousOn (fun v => -(A v * F v)) (Set.uIcc t T) := by
      rwa [Set.uIcc_of_le htT]
    exact h'.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htT hGcont hGderiv hint
  have hneg : ∫ v in t..T, -(A v * F v) = - ∫ v in t..T, A v * F v := by
    rw [intervalIntegral.integral_neg]
  have hGT : G T = 0 := by simp [G, hAT]
  have hGt : G t = 4 * Real.pi * chi * (T - t) - A t := by simp [G]
  rw [hneg, hGT, hGt] at hFTC
  linarith

/-! ## The finite-dimensional inverse function theorem -/

/-- A smooth map `R^k -> R^k` whose derivative at zero is bijective prescribes all sufficiently
small values near `Phi 0` by parameters near zero.  This is the finite-dimensional IFT step of
`prop:finite-area-defects` (`paper/generic-type-i.tex`, lines 27530--27544); it uses
`FiniteDimensionalIFT.exists_contDiffOn_right_inverse_ball` from
`GenericTypeI/Category/Access.lean`. -/
theorem prescribesAreasIndependently_of_contDiffOn
    {k : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U) (h0U : (0 : Fin k → ℝ) ∈ U)
    (Φ : (Fin k → ℝ) → (Fin k → ℝ))
    (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hderiv : Function.Bijective (fderiv ℝ Φ 0)) :
    PrescribesAreasIndependently Φ := by
  intro ε hε
  let E := Fin k → ℝ
  let T : E →ₗ[ℝ] E := (fderiv ℝ Φ 0).toLinearMap
  have hT : Function.Bijective T := hderiv
  let b : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective T ⟨hT.1, hT.2⟩
  let f' : E ≃L[ℝ] E :=
    b.toContinuousLinearEquivOfContinuous (LinearMap.continuous_of_finiteDimensional T)
  have hf'coe : (f' : E →L[ℝ] E) = fderiv ℝ Φ 0 := by
    ext x
    rfl
  have hder : HasFDerivAt Φ (f' : E →L[ℝ] E) 0 := by
    rw [hf'coe]
    exact ((hΦ.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨δ, hδ, g, hg, hg0, hright, hgV⟩ :=
    FiniteDimensionalIFT.exists_contDiffOn_right_inverse_ball
      (f := Φ) (U := U) (V := Metric.ball (0 : E) ε) (a := 0)
      hU h0U Metric.isOpen_ball (Metric.mem_ball_self hε) hΦ f' hder
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hyball : Φ 0 + y ∈ Metric.ball (Φ 0) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa using hy
  refine ⟨g (Φ 0 + y), ?_, ?_⟩
  · have := hgV (Φ 0 + y) hyball
    rw [Metric.mem_ball, dist_eq_norm] at this
    simpa using this
  · exact hright (Φ 0 + y) hyball

/-- The minimal IFT input needed by `prop:finite-area-defects`: on an open neighbourhood of
zero the area map is `C^infinity` and its derivative at zero is bijective.  The construction of
the metric family and of the continuations, and the proof that the area derivative is bijective,
are the geometric input isolated by this predicate. -/
def HasInvertibleAreaMap {k : ℕ} (Phi : (Fin k → ℝ) → (Fin k → ℝ)) : Prop :=
  ∃ U : Set (Fin k → ℝ), IsOpen U ∧ (0 : Fin k → ℝ) ∈ U ∧
    ContDiffOn ℝ ∞ Phi U ∧ Function.Bijective (fderiv ℝ Phi 0)

/-- The IFT step of `prop:finite-area-defects` from the isolated input
`HasInvertibleAreaMap`. -/
theorem prescribesAreasIndependently_of_hasInvertibleAreaMap
    {k : ℕ} {Phi : (Fin k → ℝ) → (Fin k → ℝ)}
    (h : HasInvertibleAreaMap Phi) : PrescribesAreasIndependently Phi := by
  obtain ⟨U, hU, h0U, hPhi, hbij⟩ := h
  exact prescribesAreasIndependently_of_contDiffOn hU h0U Phi hPhi hbij

/-! ## The quantitative separation step of `prop:uniform-stable-areas` -/

/-- The uniform bound and density input of `prop:uniform-stable-areas`: the later functionals
are uniformly bounded on the range of the later propagators, the cutoff is small, and the range
of the earlier propagator is dense enough to approximate the cutoff while keeping the earlier
area functional positive.  This packages the hypotheses of `exists_separating_vector`. -/
def UniformStableAreaBound
    {E iota : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] ℝ) (L : iota → E →L[ℝ] ℝ) (W : iota → E →L[ℝ] E)
    (C : ℝ) (k : E) : Prop :=
  C * ‖k‖ < T k / 4 ∧
    (∀ i v, |L i (W i v)| ≤ C * ‖v‖) ∧
    (∀ delta : ℝ, 0 < delta → ∃ v : E, ‖v - k‖ < delta ∧ T k / 2 ≤ T v)

/-- Abstract separation lemma: a positive earlier functional `T` and a family of later
functionals `L i ∘ W i` with a uniform bound `|L i (W i v)| <= C ||v||` can be separated by one
vector.  This is the last step of the proof of `prop:uniform-stable-areas`
(`paper/generic-type-i.tex`, lines 27635--27658): choose a cutoff `k` with small `L^1` norm,
approximate it in the range of the earlier propagator, and scale.  `happrox` is the density
and continuity input; `hsmall` is the smallness of the cutoff. -/
theorem exists_separating_vector
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] ℝ) (L : ι → E →L[ℝ] ℝ) (W : ι → E →L[ℝ] E)
    (C : ℝ) (hC : 0 ≤ C) (k : E) (hk : 0 < T k)
    (hsmall : C * ‖k‖ < T k / 4)
    (hbound : ∀ i v, |L i (W i v)| ≤ C * ‖v‖)
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ v : E, ‖v - k‖ < δ ∧ T k / 2 ≤ T v) :
    ∃ v : E, ∀ i : ι, 1 ≤ T v - L i (W i v) := by
  have hTk : 0 < T k := hk
  let δ : ℝ := (T k / 4 - C * ‖k‖) / (2 * (C + 1))
  have hδpos : 0 < δ := by
    have hnum : 0 < T k / 4 - C * ‖k‖ := by linarith
    have hden : 0 < 2 * (C + 1) := by positivity
    exact div_pos hnum hden
  obtain ⟨v0, hv0, hTv0⟩ := happrox δ hδpos
  have hCδ : C * δ ≤ (T k / 4 - C * ‖k‖) / 2 := by
    have hden : 0 < C + 1 := by positivity
    have hratio : C / (C + 1) ≤ 1 := by
      rw [div_le_one hden]
      linarith
    calc
      C * δ = (C / (C + 1)) * ((T k / 4 - C * ‖k‖) / 2) := by
        rw [show δ = (T k / 4 - C * ‖k‖) / (2 * (C + 1)) by rfl]
        field_simp [hden.ne']
      _ ≤ 1 * ((T k / 4 - C * ‖k‖) / 2) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (T k / 4 - C * ‖k‖) / 2 := one_mul _
  have hLbound : ∀ i, |L i (W i v0)| ≤ (3 * T k) / 8 := by
    intro i
    have hdiff : W i v0 = W i k + W i (v0 - k) := by
      rw [map_sub, add_sub_cancel]
    have hLdiff : L i (W i v0) = L i (W i k) + L i (W i (v0 - k)) := by
      rw [hdiff, map_add]
    have h1 : |L i (W i k)| ≤ C * ‖k‖ := hbound i k
    have h2 : |L i (W i (v0 - k))| ≤ C * ‖v0 - k‖ := hbound i (v0 - k)
    have h3 : C * ‖v0 - k‖ ≤ C * δ :=
      mul_le_mul_of_nonneg_left hv0.le hC
    have h4 : |L i (W i v0)| ≤ C * ‖k‖ + C * δ := by
      rw [hLdiff]
      calc
        |L i (W i k) + L i (W i (v0 - k))| ≤
            |L i (W i k)| + |L i (W i (v0 - k))| := abs_add_le _ _
        _ ≤ C * ‖k‖ + C * δ := add_le_add h1 (h2.trans h3)
    have h5 : C * ‖k‖ + C * δ ≤ (3 * T k) / 8 := by
      nlinarith [hCδ, hsmall]
    exact h4.trans h5
  let lam : ℝ := 8 / T k
  have hlampos : 0 < lam := by positivity
  refine ⟨lam • v0, ?_⟩
  intro i
  have hTw : T (lam • v0) = lam * T v0 := by simp
  have hLw : L i (W i (lam • v0)) = lam * L i (W i v0) := by
    rw [map_smul, map_smul, smul_eq_mul]
  have hlow : T k / 8 ≤ T v0 - L i (W i v0) := by
    have hL := hLbound i
    have hL' : L i (W i v0) ≤ (3 * T k) / 8 := (le_abs_self _).trans hL
    linarith
  rw [hTw, hLw]
  have hone : lam * (T k / 8) = 1 := by
    rw [show lam = 8 / T k by rfl]
    field_simp [hTk.ne']
  calc
    1 = lam * (T k / 8) := hone.symm
    _ ≤ lam * (T v0 - L i (W i v0)) :=
      mul_le_mul_of_nonneg_left hlow hlampos.le
    _ = lam * T v0 - lam * L i (W i v0) := by ring


/-- The separation conclusion of `prop:uniform-stable-areas` from the isolated uniform bound
`UniformStableAreaBound`. -/
theorem uniformStableArea_separation_of_bound
    {E iota : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] ℝ) (L : iota → E →L[ℝ] ℝ) (W : iota → E →L[ℝ] E)
    (C : ℝ) (k : E) (hC : 0 ≤ C) (hk : 0 < T k)
    (h : UniformStableAreaBound T L W C k) :
    ∃ v : E, ∀ i : iota, 1 ≤ T v - L i (W i v) := by
  obtain ⟨hsmall, hbound, happrox⟩ := h
  exact exists_separating_vector T L W C hC k hk hsmall hbound happrox

/-! ## Leaf calculus for a `CmcNeckFamily` -/

section LeafCalculus

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
  [CompactSpace S] [T2Space S] [ConnectedSpace S]

omit [CompactSpace M] [ConnectedSpace M] [IsManifold SurfModel 1 S] [ConnectedSpace S] in
/-- The leaf derivative `partial_l f = b^{-1} partial_r f` evaluated at a point where
`partial_r f = Ar`.  This is the definition of `cmcDLeaf` (`paper/generic-type-i.tex`,
line 27377), written in terms of a `HasDerivAt` witness so that no differentiability is
silently assumed. -/
lemma cmcDLeaf_eq_of_hasDerivAt (F : CmcNeckFamily (M := M) (S := S))
    (f : ℝ → ℝ → ℝ) (r t Ar : ℝ)
    (hf : HasDerivAt (fun s => f s t) Ar r)
    (hb : cmcb (M := M) (S := S) F r t ≠ 0) :
    cmcDLeaf (M := M) (S := S) F f r t =
      Ar / cmcb (M := M) (S := S) F r t := by
  unfold cmcDLeaf
  rw [hf.deriv]
  field_simp [hb]

omit [CompactSpace M] [ConnectedSpace M] [IsManifold SurfModel 1 S] [ConnectedSpace S] in
/-- Product rule for the leaf derivative: if `partial_r f = b df` and `partial_r g = b dg`, then
`partial_l (f g) = df g + f dg`.  This is the variational product rule used in the proof of
`prop:area-cmc` (`paper/generic-type-i.tex`, lines 27405--27416). -/
lemma cmcDLeaf_mul (F : CmcNeckFamily (M := M) (S := S)) (r t df dg : ℝ)
    (f g : ℝ → ℝ → ℝ)
    (hf : HasDerivAt (fun s => f s t) (cmcb (M := M) (S := S) F r t * df) r)
    (hg : HasDerivAt (fun s => g s t) (cmcb (M := M) (S := S) F r t * dg) r)
    (hb : cmcb (M := M) (S := S) F r t ≠ 0) :
    cmcDLeaf (M := M) (S := S) F (fun s u => f s u * g s u) r t =
      df * g r t + f r t * dg := by
  have hprod : HasDerivAt (fun s => f s t * g s t)
      ((cmcb (M := M) (S := S) F r t * df) * g r t +
        f r t * (cmcb (M := M) (S := S) F r t * dg)) r := by
    have h := HasDerivAt.mul hf hg
    convert h using 1
  unfold cmcDLeaf
  rw [hprod.deriv]
  field_simp [hb]

omit [CompactSpace M] [ConnectedSpace M] [IsManifold SurfModel 1 S] [ConnectedSpace S] in
/-- First variation of area in the CMC foliation: if `partial_r A = A b H`, then
`partial_l A = A H` (`paper/generic-type-i.tex`, line 27404). -/
lemma cmcDLeaf_area_eq (F : CmcNeckFamily (M := M) (S := S)) (r t : ℝ)
    (hA : HasDerivAt (fun s => cmcArea (M := M) (S := S) F s t)
      (cmcArea (M := M) (S := S) F r t * cmcb (M := M) (S := S) F r t *
        cmcMeanCurvature (M := M) (S := S) F r t) r)
    (hb : cmcb (M := M) (S := S) F r t ≠ 0) :
    cmcDLeaf (M := M) (S := S) F (cmcArea (M := M) (S := S) F) r t =
      cmcArea (M := M) (S := S) F r t *
        cmcMeanCurvature (M := M) (S := S) F r t := by
  rw [cmcDLeaf_eq_of_hasDerivAt (M := M) (S := S) F
    (cmcArea (M := M) (S := S) F) r t _ hA hb]
  field_simp [hb]

omit [CompactSpace M] [ConnectedSpace M] [IsManifold SurfModel 1 S] [ConnectedSpace S] in
/-- The second leaf derivative of the area, `partial_l^2 A = A (H^2 + partial_l H)`.  This is
the identity obtained by differentiating `partial_l A = A H` in the leaf direction
(`paper/generic-type-i.tex`, line 27415). -/
lemma cmcDLeaf_second_area (F : CmcNeckFamily (M := M) (S := S)) (r t : ℝ)
    (hA : ∀ s u, HasDerivAt (fun v => cmcArea (M := M) (S := S) F v u)
      (cmcArea (M := M) (S := S) F s u * cmcb (M := M) (S := S) F s u *
        cmcMeanCurvature (M := M) (S := S) F s u) s)
    (hH : HasDerivAt (fun s => cmcMeanCurvature (M := M) (S := S) F s t)
      (cmcb (M := M) (S := S) F r t *
        cmcDLeaf (M := M) (S := S) F (cmcMeanCurvature (M := M) (S := S) F) r t) r)
    (hbAll : ∀ s u, cmcb (M := M) (S := S) F s u ≠ 0) :
    cmcDLeaf (M := M) (S := S) F
        (cmcDLeaf (M := M) (S := S) F (cmcArea (M := M) (S := S) F)) r t =
      cmcArea (M := M) (S := S) F r t *
        ((cmcMeanCurvature (M := M) (S := S) F r t) ^ 2 +
          cmcDLeaf (M := M) (S := S) F (cmcMeanCurvature (M := M) (S := S) F) r t) := by
  let A := cmcArea (M := M) (S := S) F
  let H := cmcMeanCurvature (M := M) (S := S) F
  let b := cmcb (M := M) (S := S) F
  let dH := cmcDLeaf (M := M) (S := S) F H
  have hfun : cmcDLeaf (M := M) (S := S) F A = fun s u => A s u * H s u := by
    funext s u
    exact cmcDLeaf_area_eq (M := M) (S := S) F s u (hA s u) (hbAll s u)
  rw [hfun]
  have hb' : b r t ≠ 0 := hbAll r t
  have hf : HasDerivAt (fun s => A s t) (b r t * (A r t * H r t)) r := by
    have h := hA r t
    simpa [A, H, b, mul_assoc, mul_comm, mul_left_comm] using h
  have hg : HasDerivAt (fun s => H s t) (b r t * dH r t) r := by
    simpa [b, dH] using hH
  have hmul := cmcDLeaf_mul (M := M) (S := S) F r t (A r t * H r t) (dH r t)
    A H hf hg hb'
  rw [hmul]
  simp only [A, H, dH]
  ring

omit [CompactSpace M] [ConnectedSpace M] [IsManifold SurfModel 1 S] [ConnectedSpace S] in
/-- The logarithmic derivative identity `D_t log A = D_t A / A` for a positive area.  This is
the chain rule used to pass between the second and third displayed identities of
`prop:area-cmc`. -/
lemma cmcDt_log (F : CmcNeckFamily (M := M) (S := S)) (r t Ar At : ℝ)
    (hA : 0 < cmcArea (M := M) (S := S) F r t)
    (hAr : HasDerivAt (fun s => cmcArea (M := M) (S := S) F s t) Ar r)
    (hAt : HasDerivAt (fun s => cmcArea (M := M) (S := S) F r s) At t) :
    cmcDt (M := M) (S := S) F
        (fun s u => Real.log (cmcArea (M := M) (S := S) F s u)) r t =
      cmcDt (M := M) (S := S) F (cmcArea (M := M) (S := S) F) r t /
        cmcArea (M := M) (S := S) F r t := by
  have hlogAr : HasDerivAt (fun s => Real.log (cmcArea (M := M) (S := S) F s t))
      (Ar / cmcArea (M := M) (S := S) F r t) r :=
    hAr.log hA.ne'
  have hlogAt : HasDerivAt (fun s => Real.log (cmcArea (M := M) (S := S) F r s))
      (At / cmcArea (M := M) (S := S) F r t) t :=
    hAt.log hA.ne'
  unfold cmcDt cmcDLeaf
  rw [hlogAt.deriv, hlogAr.deriv, hAt.deriv, hAr.deriv]
  field_simp [hA.ne']

omit [CompactSpace M] [ConnectedSpace M] [IsManifold SurfModel 1 S] [ConnectedSpace S] in
/-- The operator `D_t - partial_l^2` applied to `A + 4 pi chi u` equals the same operator
applied to `A`, plus `4 pi chi`.  This is the linearity step that identifies the left side of
`eq:area-cmc-sign` with the defect identity of the proposition. -/
lemma cmc_shift_area (F : CmcNeckFamily (M := M) (S := S)) (r t c : ℝ)
    (hAt : HasDerivAt (fun s => cmcArea (M := M) (S := S) F r s)
      (deriv (fun s => cmcArea (M := M) (S := S) F r s) t) t) :
    (cmcDt (M := M) (S := S) F
        (fun s u => cmcArea (M := M) (S := S) F s u + c * u) r t -
      cmcDLeaf (M := M) (S := S) F
        (cmcDLeaf (M := M) (S := S) F
          (fun s u => cmcArea (M := M) (S := S) F s u + c * u)) r t) =
    (cmcDt (M := M) (S := S) F (cmcArea (M := M) (S := S) F) r t -
      cmcDLeaf (M := M) (S := S) F
        (cmcDLeaf (M := M) (S := S) F (cmcArea (M := M) (S := S) F)) r t) + c := by
  have hshift : ∀ s u, cmcDLeaf (M := M) (S := S) F
      (fun s u => cmcArea (M := M) (S := S) F s u + c * u) s u =
      cmcDLeaf (M := M) (S := S) F (cmcArea (M := M) (S := S) F) s u := by
    intro s u
    unfold cmcDLeaf
    congr 1
    simp
  have hshift_fn : cmcDLeaf (M := M) (S := S) F
      (fun s u => cmcArea (M := M) (S := S) F s u + c * u) =
      cmcDLeaf (M := M) (S := S) F (cmcArea (M := M) (S := S) F) := by
    funext s u
    exact hshift s u
  have hAt' : HasDerivAt (fun s => cmcArea (M := M) (S := S) F r s + c * s)
      (deriv (fun s => cmcArea (M := M) (S := S) F r s) t + c) t := by
    have h := hAt.add ((hasDerivAt_id t).const_mul c)
    convert h using 1
    · ext s
      simp
    · ring
  unfold cmcDt
  rw [hAt'.deriv, hAt.deriv, hshift_fn]
  ring

end LeafCalculus


/-! ## The geometric inputs of `prop:area-cmc` and the algebraic assembly -/

section AreaCmcAssembly

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
  [CompactSpace S] [T2Space S] [ConnectedSpace S]

/-- The two-sided lapse bounds `0 < m <= phi <= M` on all leaves in the slab. -/
def LapseBounds (F : CmcNeckFamily (M := M) (S := S)) (m Mphi : ℝ) : Prop :=
  (∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, m ≤ cmcPhi (M := M) (S := S) F r t x) ∧
  (∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, cmcPhi (M := M) (S := S) F r t x ≤ Mphi)

/-- `mu` is a positive first nonzero eigenvalue of `-Delta_Sigma` on every leaf. -/
def FirstEigenvalueFamily (F : CmcNeckFamily (M := M) (S := S))
    (mu : ℝ → ℝ → ℝ) : Prop :=
  (∀ r t, t ∈ Set.Ico 0 F.T → 0 < mu r t) ∧
  (∀ r t, t ∈ Set.Ico 0 F.T →
    IsFirstNonzeroEigenvalue
      (inducedSurfaceMetric (M := M) (F.g t) (F.ι r t) (F.locDiff r t)
        (F.injective r t)) (mu r t))

/-- The leaf average `<<Q>> = A^{-1} int_Sigma Q dA` of the Jacobi curvature term
`Q = |II|^2 + Ric(nu,nu)`.  It is the quantity appearing in the area evolution
`D_t A + 4 pi chi = A (H^2 - <<Q>>)` (`paper/generic-type-i.tex`, lines 27407--27414). -/
noncomputable def cmcMeanQ (F : CmcNeckFamily (M := M) (S := S)) (r t : ℝ) : ℝ :=
  leafAverage (M := M) (F.g t) (F.ι r t) (F.locDiff r t) (F.injective r t)
    (fun x => jacobiQ (M := M) (F.g t) (F.ι r t) (F.locDiff r t)
      (F.injective r t) (F.ν r t) x)

/-- Geometric inputs of `prop:area-cmc`: the first variation `partial_r A = A b H`, time
differentiability of the area, positivity of area, `b != 0`, differentiability of `H` in the
leaf direction, the area evolution `D_t A + 4 pi chi = A (H^2 - <<Q>>)`, the integrated Gauss
identity `-<<Q>> = C partial_l H + E`, and nonnegativity of the energy.  The second leaf
derivative, the logarithmic chain rule, the defect identity and the sign estimate are
*derived* from these inputs, not assumed. -/
structure AreaCmcGeometricInput (F : CmcNeckFamily (M := M) (S := S)) : Prop where
  area_r : ∀ r t,
    HasDerivAt (fun s => cmcArea (M := M) (S := S) F s t)
      (cmcArea (M := M) (S := S) F r t * cmcb (M := M) (S := S) F r t *
        cmcMeanCurvature (M := M) (S := S) F r t) r
  area_t : ∀ r t, t ∈ Set.Ico 0 F.T →
    HasDerivAt (fun s => cmcArea (M := M) (S := S) F r s)
      (deriv (fun s => cmcArea (M := M) (S := S) F r s) t) t
  area_pos : ∀ r t, t ∈ Set.Ico 0 F.T → 0 < cmcArea (M := M) (S := S) F r t
  b_ne : ∀ r t, cmcb (M := M) (S := S) F r t ≠ 0
  height_r : ∀ r t, t ∈ Set.Ico 0 F.T →
    HasDerivAt (fun s => cmcMeanCurvature (M := M) (S := S) F s t)
      (cmcb (M := M) (S := S) F r t *
        cmcDLeaf (M := M) (S := S) F (cmcMeanCurvature (M := M) (S := S) F) r t) r
  area_evolution : ∀ r t, t ∈ Set.Ico 0 F.T →
    cmcDt (M := M) (S := S) F (cmcArea (M := M) (S := S) F) r t +
        4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
          (F.locDiff r t) (F.injective r t) =
      cmcArea (M := M) (S := S) F r t *
        ((cmcMeanCurvature (M := M) (S := S) F r t) ^ 2 - cmcMeanQ (M := M) (S := S) F r t)
  gauss_average : ∀ r t, t ∈ Set.Ico 0 F.T →
    - cmcMeanQ (M := M) (S := S) F r t =
      cmcC (M := M) (S := S) F r t *
          cmcDLeaf (M := M) (S := S) F (cmcMeanCurvature (M := M) (S := S) F) r t +
        cmcE (M := M) (S := S) F r t
  energy_nonneg : ∀ r t, t ∈ Set.Ico 0 F.T → 0 ≤ cmcE (M := M) (S := S) F r t

/-- Poincare input of `prop:area-cmc`: `C - 1 >= 0` and
`C - 1 <= M^2 E / (m mu)` under the lapse bounds and the first-eigenvalue hypothesis. -/
structure AreaCmcPoincareInput (F : CmcNeckFamily (M := M) (S := S)) : Prop where
  C_ge_one : ∀ (m Mphi : ℝ), 0 < m → LapseBounds (M := M) (S := S) F m Mphi →
    ∀ mu : ℝ → ℝ → ℝ, FirstEigenvalueFamily (M := M) (S := S) F mu →
      ∀ r t, t ∈ Set.Ico 0 F.T → 0 ≤ cmcC (M := M) (S := S) F r t - 1
  poincare : ∀ (m Mphi : ℝ), 0 < m → LapseBounds (M := M) (S := S) F m Mphi →
    ∀ mu : ℝ → ℝ → ℝ, FirstEigenvalueFamily (M := M) (S := S) F mu →
      ∀ r t, t ∈ Set.Ico 0 F.T →
        cmcC (M := M) (S := S) F r t - 1 ≤
          Mphi ^ 2 * cmcE (M := M) (S := S) F r t / (m * mu r t)

omit [CompactSpace M] [ConnectedSpace M] [ConnectedSpace S] in
/-- The defect identity follows algebraically from the area evolution, the integrated Gauss
identity and the second leaf derivative of the area.  This is the derivation at
`paper/generic-type-i.tex`, lines 27407--27417. -/
lemma cmcDefect_of_evolution (F : CmcNeckFamily (M := M) (S := S)) (r t : ℝ)
    (hsecond : cmcDLeaf (M := M) (S := S) F
        (cmcDLeaf (M := M) (S := S) F (cmcArea (M := M) (S := S) F)) r t =
      cmcArea (M := M) (S := S) F r t *
        ((cmcMeanCurvature (M := M) (S := S) F r t) ^ 2 +
          cmcDLeaf (M := M) (S := S) F (cmcMeanCurvature (M := M) (S := S) F) r t))
    (hevol : cmcDt (M := M) (S := S) F (cmcArea (M := M) (S := S) F) r t +
        4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
          (F.locDiff r t) (F.injective r t) =
      cmcArea (M := M) (S := S) F r t *
        ((cmcMeanCurvature (M := M) (S := S) F r t) ^ 2 - cmcMeanQ (M := M) (S := S) F r t))
    (hgauss : -cmcMeanQ (M := M) (S := S) F r t =
      cmcC (M := M) (S := S) F r t *
          cmcDLeaf (M := M) (S := S) F (cmcMeanCurvature (M := M) (S := S) F) r t +
        cmcE (M := M) (S := S) F r t) :
    (cmcDt (M := M) (S := S) F (cmcArea (M := M) (S := S) F) r t -
        cmcDLeaf (M := M) (S := S) F
          (cmcDLeaf (M := M) (S := S) F (cmcArea (M := M) (S := S) F)) r t) +
      4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
        (F.locDiff r t) (F.injective r t) =
      cmcArea (M := M) (S := S) F r t *
        (cmcE (M := M) (S := S) F r t +
          (cmcC (M := M) (S := S) F r t - 1) *
            cmcDLeaf (M := M) (S := S) F
              (cmcMeanCurvature (M := M) (S := S) F) r t) := by
  rw [hsecond]
  let A := cmcArea (M := M) (S := S) F r t
  let H := cmcMeanCurvature (M := M) (S := S) F r t
  let C := cmcC (M := M) (S := S) F r t
  let E := cmcE (M := M) (S := S) F r t
  let dH := cmcDLeaf (M := M) (S := S) F
    (cmcMeanCurvature (M := M) (S := S) F) r t
  let Q := cmcMeanQ (M := M) (S := S) F r t
  let Dt := cmcDt (M := M) (S := S) F (cmcArea (M := M) (S := S) F) r t
  let chi := surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
    (F.locDiff r t) (F.injective r t)
  change (Dt - A * (H ^ 2 + dH)) + 4 * Real.pi * chi = A * (E + (C - 1) * dH)
  have hevol' : Dt + 4 * Real.pi * chi = A * (H ^ 2 - Q) := hevol
  have hgauss' : -Q = C * dH + E := hgauss
  calc
    (Dt - A * (H ^ 2 + dH)) + 4 * Real.pi * chi
        = (Dt + 4 * Real.pi * chi) - A * (H ^ 2 + dH) := by ring
    _ = A * (H ^ 2 - Q) - A * (H ^ 2 + dH) := by rw [hevol']
    _ = A * (-Q - dH) := by ring
    _ = A * ((C * dH + E) - dH) := by rw [hgauss']
    _ = A * (E + (C - 1) * dH) := by ring

/-- The four conclusions of `prop:area-cmc`, in the same order as the statement layer. -/
structure AreaCmcConclusions (F : CmcNeckFamily (M := M) (S := S)) : Prop where
  log_first : ∀ r t, t ∈ Set.Ico 0 F.T →
    cmcDLeaf (M := M) (S := S) F
        (fun s u => Real.log (cmcArea (M := M) (S := S) F s u)) r t =
      cmcMeanCurvature (M := M) (S := S) F r t
  log_dt : ∀ r t, t ∈ Set.Ico 0 F.T →
    cmcDt (M := M) (S := S) F
        (fun s u => Real.log (cmcArea (M := M) (S := S) F s u)) r t =
      cmcC (M := M) (S := S) F r t *
          cmcDLeaf (M := M) (S := S) F (cmcMeanCurvature (M := M) (S := S) F) r t +
        (cmcMeanCurvature (M := M) (S := S) F r t) ^ 2 +
        cmcE (M := M) (S := S) F r t -
        4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
          (F.locDiff r t) (F.injective r t) /
          cmcArea (M := M) (S := S) F r t
  defect : ∀ r t, t ∈ Set.Ico 0 F.T →
    (cmcDt (M := M) (S := S) F (cmcArea (M := M) (S := S) F) r t -
        cmcDLeaf (M := M) (S := S) F
          (cmcDLeaf (M := M) (S := S) F (cmcArea (M := M) (S := S) F)) r t) +
      4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
        (F.locDiff r t) (F.injective r t) =
      cmcArea (M := M) (S := S) F r t *
        (cmcE (M := M) (S := S) F r t +
          (cmcC (M := M) (S := S) F r t - 1) *
            cmcDLeaf (M := M) (S := S) F
              (cmcMeanCurvature (M := M) (S := S) F) r t)
  sign : ∀ (m Mphi : ℝ), 0 < m →
    (∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, m ≤ cmcPhi (M := M) (S := S) F r t x) →
    (∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, cmcPhi (M := M) (S := S) F r t x ≤ Mphi) →
    ∀ mu : ℝ → ℝ → ℝ,
      (∀ r t, t ∈ Set.Ico 0 F.T → 0 < mu r t) →
      (∀ r t, t ∈ Set.Ico 0 F.T →
        IsFirstNonzeroEigenvalue
          (inducedSurfaceMetric (M := M) (F.g t) (F.ι r t) (F.locDiff r t)
            (F.injective r t)) (mu r t)) →
      ∀ r t, t ∈ Set.Ico 0 F.T →
        (cmcDt (M := M) (S := S) F
            (fun s u => cmcArea (M := M) (S := S) F s u +
              4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
                (F.locDiff r t) (F.injective r t) * u) r t -
          cmcDLeaf (M := M) (S := S) F
            (cmcDLeaf (M := M) (S := S) F
              (fun s u => cmcArea (M := M) (S := S) F s u +
                4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
                  (F.locDiff r t) (F.injective r t) * u)) r t) ≥
        cmcArea (M := M) (S := S) F r t * cmcE (M := M) (S := S) F r t *
          (1 - Mphi ^ 2 * negPart (cmcDLeaf (M := M) (S := S) F
            (cmcMeanCurvature (M := M) (S := S) F) r t) / (m * mu r t))

omit [CompactSpace M] [ConnectedSpace M] [ConnectedSpace S] in
/-- `prop:area-cmc` from its geometric inputs: the first variation is unchanged, the second
displayed identity is derived from the defect identity and `partial_l^2 A = A(H^2+partial_l H)`,
the third is the defect identity, and the sign estimate is `area_sign_of_defect`. -/
theorem areaCmcConclusions (F : CmcNeckFamily (M := M) (S := S))
    (hgeo : AreaCmcGeometricInput (M := M) (S := S) F)
    (hpoin : AreaCmcPoincareInput (M := M) (S := S) F) :
    AreaCmcConclusions (M := M) (S := S) F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t ht
    have hlog : HasDerivAt (fun s => Real.log (cmcArea (M := M) (S := S) F s t))
        (cmcb (M := M) (S := S) F r t *
          cmcMeanCurvature (M := M) (S := S) F r t) r := by
      have h := (hgeo.area_r r t).log (hgeo.area_pos r t ht).ne'
      convert h using 1
      field_simp [(hgeo.area_pos r t ht).ne']
    rw [cmcDLeaf_eq_of_hasDerivAt (M := M) (S := S) F
      (fun s u => Real.log (cmcArea (M := M) (S := S) F s u)) r t _ hlog
      (hgeo.b_ne r t)]
    field_simp [(hgeo.b_ne r t)]
  · intro r t ht
    have hlog := cmcDt_log (M := M) (S := S) F r t
      (cmcArea (M := M) (S := S) F r t * cmcb (M := M) (S := S) F r t *
        cmcMeanCurvature (M := M) (S := S) F r t)
      (deriv (fun s => cmcArea (M := M) (S := S) F r s) t)
      (hgeo.area_pos r t ht) (hgeo.area_r r t) (hgeo.area_t r t ht)
    have hsec := cmcDLeaf_second_area (M := M) (S := S) F r t
      hgeo.area_r (hgeo.height_r r t ht) hgeo.b_ne
    have hdef := cmcDefect_of_evolution (M := M) (S := S) F r t
      hsec (hgeo.area_evolution r t ht) (hgeo.gauss_average r t ht)
    rw [hlog]
    rw [hsec] at hdef
    have hDt : cmcDt (M := M) (S := S) F (cmcArea (M := M) (S := S) F) r t =
        cmcArea (M := M) (S := S) F r t *
            (cmcC (M := M) (S := S) F r t *
                cmcDLeaf (M := M) (S := S) F
                  (cmcMeanCurvature (M := M) (S := S) F) r t +
              (cmcMeanCurvature (M := M) (S := S) F r t) ^ 2 +
              cmcE (M := M) (S := S) F r t) -
          4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
            (F.locDiff r t) (F.injective r t) := by
      nlinarith [hdef]
    rw [hDt]
    field_simp [(hgeo.area_pos r t ht).ne']
  · intro r t ht
    have hsec := cmcDLeaf_second_area (M := M) (S := S) F r t
      hgeo.area_r (hgeo.height_r r t ht) hgeo.b_ne
    exact cmcDefect_of_evolution (M := M) (S := S) F r t
      hsec (hgeo.area_evolution r t ht) (hgeo.gauss_average r t ht)
  · intro m Mphi hm hml hmM mu hmu_pos hmu_eig r t ht
    have hlap : LapseBounds (M := M) (S := S) F m Mphi := ⟨hml, hmM⟩
    have hmu : FirstEigenvalueFamily (M := M) (S := S) F mu := ⟨hmu_pos, hmu_eig⟩
    have hC0 := hpoin.C_ge_one m Mphi hm hlap mu hmu r t ht
    have hC1 := hpoin.poincare m Mphi hm hlap mu hmu r t ht
    have hsec := cmcDLeaf_second_area (M := M) (S := S) F r t
      hgeo.area_r (hgeo.height_r r t ht) hgeo.b_ne
    have hD := area_sign_of_defect
      (A := cmcArea (M := M) (S := S) F r t)
      (E := cmcE (M := M) (S := S) F r t)
      (C := cmcC (M := M) (S := S) F r t)
      (dH := cmcDLeaf (M := M) (S := S) F
        (cmcMeanCurvature (M := M) (S := S) F) r t)
      (D := (cmcDt (M := M) (S := S) F (cmcArea (M := M) (S := S) F) r t -
        cmcDLeaf (M := M) (S := S) F
          (cmcDLeaf (M := M) (S := S) F (cmcArea (M := M) (S := S) F)) r t) +
        4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
          (F.locDiff r t) (F.injective r t))
      (M := Mphi) (m := m) (mu := mu r t)
      (hgeo.area_pos r t ht) (hgeo.energy_nonneg r t ht) hm (hmu_pos r t ht)
      hC0 hC1 (cmcDefect_of_evolution (M := M) (S := S) F r t
        hsec (hgeo.area_evolution r t ht) (hgeo.gauss_average r t ht))
    rw [cmc_shift_area (M := M) (S := S) F r t
      (4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
        (F.locDiff r t) (F.injective r t)) (hgeo.area_t r t ht)]
    exact hD

end AreaCmcAssembly


/-- Fixed version of `PropAreaCmcStatement`: the same four conclusions, with the regularity
and geometric inputs `AreaCmcGeometricInput` and the Poincare input `AreaCmcPoincareInput`
made explicit.  The literal statement quantifies over `CmcNeckFamily` without asserting that
`cmcArea`, `cmcb`, `cmcMeanCurvature` and the averages are differentiable in `(r,t)`, and
without asserting positivity of area and `b`; those are the encoding gaps fixed here. -/
def PropAreaCmcStatementOfInputs : Prop :=
  ∀ (M : Type uC) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (S : Type vC) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S],
  ∀ (F : CmcNeckFamily (M := M) (S := S)),
    AreaCmcGeometricInput (M := M) (S := S) F →
    AreaCmcPoincareInput (M := M) (S := S) F →
    AreaCmcConclusions (M := M) (S := S) F

/-- The fixed statement is exactly `areaCmcConclusions` with its inputs exposed. -/
theorem propAreaCmcStatementOfInputs : PropAreaCmcStatementOfInputs := by
  intro M _ _ _ _ _ _ _ S _ _ _ _ _ _ _ F hgeo hpoin
  exact areaCmcConclusions (M := M) (S := S) F hgeo hpoin

/-- The geometric input of `prop:area-cmc`, uniformly over all closed three-manifolds and
surfaces. -/
def AreaCmcGeometricInputAll : Prop :=
  ∀ (M : Type uC) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (S : Type vC) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S],
    ∀ (F : CmcNeckFamily (M := M) (S := S)),
      (∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, 0 < cmcAlpha (M := M) (S := S) F r t x) →
      AreaCmcGeometricInput (M := M) (S := S) F

/-- The Poincare input of `prop:area-cmc`, uniformly over all closed three-manifolds and
surfaces. -/
def AreaCmcPoincareInputAll : Prop :=
  ∀ (M : Type uC) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (S : Type vC) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S],
    ∀ (F : CmcNeckFamily (M := M) (S := S)),
      AreaCmcPoincareInput (M := M) (S := S) F

/-- `PropAreaCmcStatement` follows from the geometric and Poincare inputs.  This is a
non-circular reduction: the inputs are the first-variation and defect identities plus the
Poincare bound, not the four conclusions. -/
theorem propAreaCmc_of_geometric
    (hgeo : AreaCmcGeometricInputAll.{uC, vC}) (hpoin : AreaCmcPoincareInputAll.{uC, vC}) :
    PropAreaCmcStatement.{uC, vC} := by
  intro M _ _ _ _ _ _ _ S _ _ _ _ _ _ _ F hAlpha
  have h := areaCmcConclusions (M := M) (S := S) F (hgeo M S F hAlpha) (hpoin M S F)
  exact ⟨h.log_first, h.log_dt, h.defect, h.sign⟩


/-! ## The integral identity of `cor:area-jacobi` -/

/-- If a function is continuous on `[t,T]` and has left limit `0` at `T`, then its value at
`T` is `0`.  This removes the endpoint equality from the corollary input. -/
lemma eq_zero_of_tendsto_nhdsLT_of_continuousOn
    {f : ℝ → ℝ} {t T : ℝ} (htT : t < T)
    (hcont : ContinuousOn f (Set.Icc t T))
    (hlim : Tendsto f (𝓝[<] T) (𝓝 0)) : f T = 0 := by
  have hT : T ∈ Set.Icc t T := ⟨htT.le, le_rfl⟩
  have hcont_at : ContinuousWithinAt f (Set.Icc t T) T := hcont T hT
  have hmono : Set.Ioo t T ⊆ Set.Icc t T := Set.Ioo_subset_Icc_self
  have hcont' : Tendsto f (𝓝[Set.Ioo t T] T) (𝓝 (f T)) := hcont_at.mono hmono
  rw [nhdsWithin_Ioo_eq_nhdsLT htT] at hcont'
  exact tendsto_nhds_unique hcont' hlim

/-- The integral identity and nonnegativity of the integrand in `cor:area-jacobi`: if the area
`A` along the minimizing branch is continuous, tends to zero at `T`, and satisfies the ODE
`A' = A F - 4 pi chi`, and both `A` and `F` are nonnegative, then
`4 pi chi (T-t) - A t = ∫_t^T A F` and the integrand is nonnegative on `[t,T)`.  The spectral
and geometric facts producing `A` and `F` are not formalized here; this is the ODE core of
`paper/generic-type-i.tex`, lines 27448--27461. -/
theorem corAreaJacobi_integral
    {A F : ℝ → ℝ} {chi t T : ℝ} (htT : t ≤ T)
    (hAcont : ContinuousOn A (Set.Icc t T))
    (hFcont : ContinuousOn F (Set.Icc t T))
    (hAT : A T = 0)
    (hderiv : ∀ v ∈ Set.Ioo t T,
      HasDerivAt A (A v * F v - 4 * Real.pi * chi) v)
    (hA_nonneg : ∀ v ∈ Set.Icc t T, 0 ≤ A v)
    (hF_nonneg : ∀ v ∈ Set.Icc t T, 0 ≤ F v) :
    4 * Real.pi * chi * (T - t) - A t = ∫ v in t..T, A v * F v ∧
      (∀ v ∈ Set.Ico t T, 0 ≤ A v * F v) := by
  refine ⟨area_integral_identity_of_ode htT hAcont hFcont hAT hderiv, ?_⟩
  intro v hv
  exact mul_nonneg (hA_nonneg v (Set.Ico_subset_Icc_self hv))
    (hF_nonneg v (Set.Ico_subset_Icc_self hv))

/-! ## A fixed statement for `cor:area-jacobi` -/

/-- Fixed version of `CorAreaJacobiStatement`.  The literal statement allows the terminal time
`T` to exceed the maximal time `F.T` of the Ricci flow and allows negative `t0`; both are
meaningful for the definitions but not for the geometric identity, which uses the area-cmc
equation only on `[0,F.T)`.  The fixed statement adds `T <= F.T` and `0 <= t0`. -/
def CorAreaJacobiStatementOfInputs : Prop :=
  ∀ (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S],
  ∀ (F : CmcNeckFamily (M := M) (S := S)) (r : ℝ → ℝ) (T t0 : ℝ),
    ContDiff ℝ ∞ r →
    t0 < T →
    T ≤ F.T →
    0 ≤ t0 →
    (∀ t ∈ Set.Ico t0 T, IsLocalMinOnLine (cmcArea (M := M) (S := S) F) (r t) t) →
    Tendsto (fun t => cmcArea (M := M) (S := S) F (r t) t) (𝓝[<] T) (𝓝 0) →
    (∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, 0 < cmcPhi (M := M) (S := S) F r t x) →
    ∀ t ∈ Set.Ico t0 T,
      ∃ (e : ℝ → C^∞⟮SurfModel, S; ℝ⟯) (lam : ℝ → ℝ),
        (∀ v ∈ Set.Ico t T,
          IsLowestJacobiEigenfunction (M := M) (S := S) F (r v) v (e v) (lam v)) ∧
        (∀ v ∈ Set.Ico t T, 0 ≤ lam v) ∧
        4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι (r t) t)
            (F.locDiff (r t) t) (F.injective (r t) t) * (T - t) -
          cmcArea (M := M) (S := S) F (r t) t =
          ∫ v in t..T,
            cmcArea (M := M) (S := S) F (r v) v *
              (cmcC (M := M) (S := S) F (r v) v * lam v *
                  (leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                    (F.injective (r v) v)
                    (fun x => (e v) x * cmcPhi (M := M) (S := S) F (r v) v x) /
                leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                  (F.injective (r v) v) (fun x => (e v) x)) +
                cmcE (M := M) (S := S) F (r v) v) ∂MeasureTheory.volume ∧
        (∀ v ∈ Set.Ico t T,
          0 ≤ cmcArea (M := M) (S := S) F (r v) v *
            (cmcC (M := M) (S := S) F (r v) v * lam v *
                (leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                  (F.injective (r v) v)
                  (fun x => (e v) x * cmcPhi (M := M) (S := S) F (r v) v x) /
              leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                (F.injective (r v) v) (fun x => (e v) x)) +
              cmcE (M := M) (S := S) F (r v) v))


/-! ## `prop:finite-area-defects` from the IFT input -/

def FiniteAreaIFTInput : Prop :=
  ∀ (M : Type uF) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (k : ℕ) (Surf : Fin k → Type vF) [∀ i, TopologicalSpace (Surf i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Surf i)]
    [∀ i, IsManifold SurfModel ∞ (Surf i)] [∀ i, IsManifold SurfModel 1 (Surf i)]
    [∀ i, CompactSpace (Surf i)] [∀ i, T2Space (Surf i)] [∀ i, ConnectedSpace (Surf i)],
    ∀ (g0 : Met AmbModel M) (times : Fin k → ℝ)
      (base : ∀ i, MinimalSurfaceData (M := M) (S := Surf i)
        (maximalFlowMetric g0.toMetric (times i))),
      (∀ i j : Fin k, i < j → times i < times j) →
      (∀ i, 0 ≤ times i) →
      (∀ i, ENNReal.ofReal (times i) < maximalTime g0.toMetric) →
      (∀ i, IsNondegenerateMinimalSurface (M := M) (S := Surf i)
        (maximalFlowMetric g0.toMetric (times i)) (base i).iota
        (base i).locDiff (base i).injective (base i).nu) →
      ∀ (factor : Fin k → ℝ), (∀ i, factor i = 1 ∨ factor i = 2) →
      ∃ (G : (Fin k → ℝ) → Met AmbModel M)
        (cont : ∀ a i, MinimalSurfaceData (M := M) (S := Surf i)
          (maximalFlowMetric (G a).toMetric (times i))),
        G 0 = g0 ∧
        SmoothMetFamily (M := M) G ∧
        (∀ i, (cont 0 i).iota = (base i).iota) ∧
        (∀ a i, IsLocallyUniqueMinimalSurface (M := M) (S := Surf i)
          (maximalFlowMetric (G a).toMetric (times i)) (cont a i)) ∧
        (∀ a i, IsNondegenerateMinimalSurface (M := M) (S := Surf i)
          (maximalFlowMetric (G a).toMetric (times i)) (cont a i).iota
          (cont a i).locDiff (cont a i).injective (cont a i).nu) ∧
        HasInvertibleAreaMap (fun a i =>
          factor i * appSurfaceArea (M := M) (maximalFlowMetric (G a).toMetric (times i))
            (cont a i).iota (cont a i).locDiff (cont a i).injective)

theorem propFiniteAreaDefects_of_ift (h : FiniteAreaIFTInput.{uF, vF}) :
    PropFiniteAreaDefectsStatement.{uF, vF} := by
  intro M _ _ _ _ _ _ _ k Surf _ _ _ _ _ _ _ g0 times base htimes hnonneg hlt hnondeg factor hfactor
  obtain ⟨G, cont, hG0, hSmooth, hcont0, hlocal, hnondeg', hIFT⟩ :=
    h M k Surf g0 times base htimes hnonneg hlt hnondeg factor hfactor
  exact ⟨G, cont, hG0, hSmooth, hcont0, hlocal, hnondeg',
    prescribesAreasIndependently_of_hasInvertibleAreaMap hIFT⟩


/-! ## `cor:area-jacobi` from explicit spectral/ODE input -/

section CorAreaJacobiAssembly

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
  [CompactSpace S] [T2Space S] [ConnectedSpace S]

/-- The spectral and ODE input of `cor:area-jacobi` for one family and one terminal time. -/
structure CorAreaJacobiInput (F : CmcNeckFamily (M := M) (S := S))
    (r : ℝ → ℝ) (T t0 : ℝ) where
  cont_r : ContDiff ℝ ∞ r
  hTle : T ≤ F.T
  ht0 : 0 ≤ t0
  ht0T : t0 < T
  local_min : ∀ t ∈ Set.Ico t0 T, IsLocalMinOnLine (cmcArea (M := M) (S := S) F) (r t) t
  area_tendsto : Tendsto (fun t => cmcArea (M := M) (S := S) F (r t) t) (𝓝[<] T) (𝓝 0)
  phi_pos : ∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, 0 < cmcPhi (M := M) (S := S) F r t x
  e : ℝ → C^∞⟮SurfModel, S; ℝ⟯
  lam : ℝ → ℝ
  eig : ∀ v ∈ Set.Ico t0 T,
    IsLowestJacobiEigenfunction (M := M) (S := S) F (r v) v (e v) (lam v)
  lam_nonneg : ∀ v ∈ Set.Icc t0 T, 0 ≤ lam v
  area_nonneg : ∀ v ∈ Set.Icc t0 T, 0 ≤ cmcArea (M := M) (S := S) F (r v) v
  C_nonneg : ∀ v ∈ Set.Icc t0 T, 0 ≤ cmcC (M := M) (S := S) F (r v) v
  E_nonneg : ∀ v ∈ Set.Icc t0 T, 0 ≤ cmcE (M := M) (S := S) F (r v) v
  avg_ratio_nonneg : ∀ v ∈ Set.Icc t0 T,
    0 ≤ leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
          (F.injective (r v) v)
          (fun x => (e v) x * cmcPhi (M := M) (S := S) F (r v) v x) /
        leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
          (F.injective (r v) v) (fun x => (e v) x)
  integrand_cont : ∀ t ∈ Set.Ico t0 T,
    ContinuousOn (fun v =>
      cmcC (M := M) (S := S) F (r v) v * lam v *
          (leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
            (F.injective (r v) v)
            (fun x => (e v) x * cmcPhi (M := M) (S := S) F (r v) v x) /
          leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
            (F.injective (r v) v) (fun x => (e v) x)) +
        cmcE (M := M) (S := S) F (r v) v) (Set.Icc t T)
  area_cont : ∀ t ∈ Set.Ico t0 T,
    ContinuousOn (fun v => cmcArea (M := M) (S := S) F (r v) v) (Set.Icc t T)
  chi_const : ∀ t ∈ Set.Ico t0 T,
    surfaceEulerCharacteristic (M := M) (F.g t) (F.ι (r t) t)
      (F.locDiff (r t) t) (F.injective (r t) t) =
    surfaceEulerCharacteristic (M := M) (F.g t0) (F.ι (r t0) t0)
      (F.locDiff (r t0) t0) (F.injective (r t0) t0)
  area_deriv : ∀ v ∈ Set.Ioo t0 T,
    HasDerivAt (fun s => cmcArea (M := M) (S := S) F (r s) s)
      (cmcArea (M := M) (S := S) F (r v) v *
          (cmcC (M := M) (S := S) F (r v) v * lam v *
              (leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                (F.injective (r v) v)
                (fun x => (e v) x * cmcPhi (M := M) (S := S) F (r v) v x) /
              leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                (F.injective (r v) v) (fun x => (e v) x)) +
            cmcE (M := M) (S := S) F (r v) v) -
        4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t0) (F.ι (r t0) t0)
          (F.locDiff (r t0) t0) (F.injective (r t0) t0)) v

omit [CompactSpace M] [ConnectedSpace M] [ConnectedSpace S] in
/-- The body of `cor:area-jacobi` on the interval `[t,T)` from `CorAreaJacobiInput`.
The spectral data are the input; the integral identity is proved by
`corAreaJacobi_integral`. -/
theorem corAreaJacobi_body_at (F : CmcNeckFamily (M := M) (S := S))
    (r : ℝ → ℝ) (T t0 : ℝ) (h : CorAreaJacobiInput (M := M) (S := S) F r T t0)
    (t : ℝ) (ht : t ∈ Set.Ico t0 T) :
    ∃ (e : ℝ → C^∞⟮SurfModel, S; ℝ⟯) (lam : ℝ → ℝ),
      (∀ v ∈ Set.Ico t T,
        IsLowestJacobiEigenfunction (M := M) (S := S) F (r v) v (e v) (lam v)) ∧
      (∀ v ∈ Set.Ico t T, 0 ≤ lam v) ∧
      4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι (r t) t)
          (F.locDiff (r t) t) (F.injective (r t) t) * (T - t) -
        cmcArea (M := M) (S := S) F (r t) t =
        ∫ v in t..T,
          cmcArea (M := M) (S := S) F (r v) v *
            (cmcC (M := M) (S := S) F (r v) v * lam v *
                (leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                  (F.injective (r v) v)
                  (fun x => (e v) x * cmcPhi (M := M) (S := S) F (r v) v x) /
              leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                (F.injective (r v) v) (fun x => (e v) x)) +
              cmcE (M := M) (S := S) F (r v) v) ∂MeasureTheory.volume ∧
      (∀ v ∈ Set.Ico t T,
        0 ≤ cmcArea (M := M) (S := S) F (r v) v *
          (cmcC (M := M) (S := S) F (r v) v * lam v *
              (leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                (F.injective (r v) v)
                (fun x => (e v) x * cmcPhi (M := M) (S := S) F (r v) v x) /
            leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
              (F.injective (r v) v) (fun x => (e v) x)) +
            cmcE (M := M) (S := S) F (r v) v)) := by
  refine ⟨h.e, h.lam, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact h.eig v ⟨le_trans ht.1 hv.1, hv.2⟩
  · intro v hv
    exact h.lam_nonneg v (Set.Icc_subset_Icc ht.1 le_rfl (Set.Ico_subset_Icc_self hv))
  · have hcont := h.area_cont t ht
    have hFcont := h.integrand_cont t ht
    have hchi := h.chi_const t ht
    rw [hchi]
    exact (corAreaJacobi_integral (A := fun v => cmcArea (M := M) (S := S) F (r v) v)
      (F := fun v => cmcC (M := M) (S := S) F (r v) v * h.lam v *
          (leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
            (F.injective (r v) v)
            (fun x => (h.e v) x * cmcPhi (M := M) (S := S) F (r v) v x) /
          leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
            (F.injective (r v) v) (fun x => (h.e v) x)) +
        cmcE (M := M) (S := S) F (r v) v)
      (chi := surfaceEulerCharacteristic (M := M) (F.g t0) (F.ι (r t0) t0)
        (F.locDiff (r t0) t0) (F.injective (r t0) t0))
      (t := t) (T := T) ht.2.le hcont hFcont
      (eq_zero_of_tendsto_nhdsLT_of_continuousOn
        (f := fun v => cmcArea (M := M) (S := S) F (r v) v) ht.2 hcont h.area_tendsto)
      (fun v hv => h.area_deriv v ⟨lt_of_le_of_lt ht.1 hv.1, hv.2⟩)
      (fun v hv => h.area_nonneg v (Set.Icc_subset_Icc ht.1 le_rfl hv))
      (fun v hv => by
        have hC := h.C_nonneg v (Set.Icc_subset_Icc ht.1 le_rfl hv)
        have hl := h.lam_nonneg v (Set.Icc_subset_Icc ht.1 le_rfl hv)
        have hE := h.E_nonneg v (Set.Icc_subset_Icc ht.1 le_rfl hv)
        have ha := h.avg_ratio_nonneg v (Set.Icc_subset_Icc ht.1 le_rfl hv)
        exact add_nonneg (mul_nonneg (mul_nonneg hC hl) ha) hE)).1
  · intro v hv
    have hC := h.C_nonneg v (Set.Icc_subset_Icc ht.1 le_rfl (Set.Ico_subset_Icc_self hv))
    have hl := h.lam_nonneg v (Set.Icc_subset_Icc ht.1 le_rfl (Set.Ico_subset_Icc_self hv))
    have hE := h.E_nonneg v (Set.Icc_subset_Icc ht.1 le_rfl (Set.Ico_subset_Icc_self hv))
    have ha := h.avg_ratio_nonneg v (Set.Icc_subset_Icc ht.1 le_rfl (Set.Ico_subset_Icc_self hv))
    exact mul_nonneg (h.area_nonneg v (Set.Icc_subset_Icc ht.1 le_rfl (Set.Ico_subset_Icc_self hv)))
      (add_nonneg (mul_nonneg (mul_nonneg hC hl) ha) hE)


/-- The uniform spectral/ODE input for `cor:area-jacobi`: for every family and terminal time
there is a `CorAreaJacobiInput`. -/
def CorAreaJacobiInputAll : Prop :=
  ∀ (M : Type uJ) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (S : Type vJ) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S],
  ∀ (F : CmcNeckFamily (M := M) (S := S)) (r : ℝ → ℝ) (T t0 : ℝ),
    ContDiff ℝ ∞ r →
    t0 < T →
    T ≤ F.T →
    0 ≤ t0 →
    (∀ t ∈ Set.Ico t0 T,
      IsLocalMinOnLine (cmcArea (M := M) (S := S) F) (r t) t) →
    Tendsto (fun t => cmcArea (M := M) (S := S) F (r t) t) (𝓝[<] T) (𝓝 0) →
    (∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, 0 < cmcPhi (M := M) (S := S) F r t x) →
    Nonempty (CorAreaJacobiInput (M := M) (S := S) F r T t0)

/-- The fixed statement of `cor:area-jacobi` from the isolated spectral/ODE input. -/
theorem corAreaJacobiStatementOfInputs
    (h : CorAreaJacobiInputAll.{uJ, vJ}) :
    CorAreaJacobiStatementOfInputs.{uJ, vJ} := by
  intro M _ _ _ _ _ _ _ S _ _ _ _ _ _ _ F r T t0 hcont ht0T hTle ht0 hmin htend hphi t ht
  obtain ⟨hdata⟩ := h M S F r T t0 hcont ht0T hTle ht0 hmin htend hphi
  exact corAreaJacobi_body_at F r T t0 hdata t ht

end CorAreaJacobiAssembly



/-! ## `prop:uniform-stable-areas` from explicit analytic inputs -/


variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
variable {T : ℝ} {hT : 0 < T}
variable (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
variable (a a' A0 : ℝ)
variable (U : ℝ → ℝ → SymmTensor02Field AmbModel M → SymmTensor02Field AmbModel M)

omit [IsManifold AmbModel 1 M] [CompactSpace M] [ConnectedSpace M] in
/-- Linearity of `areaCovector` in its tensor argument, proved from the integral definition
(no integrability hypothesis is needed for scalar multiplication). -/
lemma areaCovector_smul (g : SmoothRiemannianMetric AmbModel M) (Sf : Type*)
    [TopologicalSpace Sf] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf]
    [IsManifold SurfModel ∞ Sf] [IsManifold SurfModel 1 Sf]
    [CompactSpace Sf] [T2Space Sf] [ConnectedSpace Sf]
    (D : MinimalSurfaceData (M := M) (S := Sf) g) (c : ℝ) (k : SymmTensor02Field AmbModel M) :
    areaCovector (M := M) g (S := Sf) D (c • k) =
      c * areaCovector (M := M) g (S := Sf) D k := by
  unfold areaCovector
  simp only [SymmTensor02Field.apply_smul]
  rw [show (fun x => ∑ i : Fin 2, ∑ j : Fin 2,
      surfInvGram (M := M) g D.iota D.locDiff D.injective x i j *
        (c * k.apply (D.iota x)
          (mfderiv SurfModel AmbModel D.iota x (surfBasis x i))
          (mfderiv SurfModel AmbModel D.iota x (surfBasis x j))))
      = fun x => c * (∑ i : Fin 2, ∑ j : Fin 2,
      surfInvGram (M := M) g D.iota D.locDiff D.injective x i j *
        k.apply (D.iota x)
          (mfderiv SurfModel AmbModel D.iota x (surfBasis x i))
          (mfderiv SurfModel AmbModel D.iota x (surfBasis x j))) by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring]
  rw [integral_const_mul]
  ring


omit [ConnectedSpace M] in
/-- The fixed body of `prop:uniform-stable-areas` from explicit analytic inputs: the area
covector and propagator `L^1` bounds, the tensor `L^1` triangle inequality, and the
cutoff/density estimate.  This is the two-sided fixed statement. -/
theorem uniformStableAreasBodyOfInputs
    (ha0 : 0 ≤ a) (haa' : a < a')
    (C_area C_prop : ℝ) (hCa : 0 ≤ C_area) (hCp : 0 ≤ C_prop)
    (harea : ∀ b ∈ Set.Ico a' T, ∀ (Sf : Type uS) [TopologicalSpace Sf]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf]
      [IsManifold SurfModel ∞ Sf] [IsManifold SurfModel 1 Sf]
      [CompactSpace Sf] [T2Space Sf] [ConnectedSpace Sf]
      (D : MinimalSurfaceData (M := M) (S := Sf) (S.base.metric b)),
      IsStableMinimal (M := M) (S := Sf) (S.base.metric b) D →
      appSurfaceArea (M := M) (S.base.metric b) D.iota D.locDiff D.injective ≤ A0 →
      ∀ h : SymmTensor02Field AmbModel M,
        |areaCovector (M := M) (S.base.metric b) (S := Sf) D h| ≤
          C_area * tensorL1Norm (M := M) (S.base.metric b) h)
    (hprop : ∀ b ∈ Set.Ico a' T, ∀ k : SymmTensor02Field AmbModel M,
      tensorL1Norm (M := M) (S.base.metric b) (U b a k) ≤
        C_prop * tensorL1Norm (M := M) (S.base.metric a) k)
    (hU : IsLinearizedRicciPropagator (M := M) S U)
    (hNormTriangle : ∀ (g : SmoothRiemannianMetric AmbModel M)
      (k l : SymmTensor02Field AmbModel M),
      tensorL1Norm g (k + l) ≤ tensorL1Norm g k + tensorL1Norm g l)
    (hCutoff : ∀ (Sf : Type uS) [TopologicalSpace Sf]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf]
      [IsManifold SurfModel ∞ Sf] [IsManifold SurfModel 1 Sf]
      [CompactSpace Sf] [T2Space Sf] [ConnectedSpace Sf]
      (D : MinimalSurfaceData (M := M) (S := Sf) (S.base.metric a)),
      ∃ k : SymmTensor02Field AmbModel M,
        0 < areaCovector (M := M) (S.base.metric a) (S := Sf) D k ∧
        (C_area * C_prop) * tensorL1Norm (M := M) (S.base.metric a) k <
          areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 8 ∧
        ∀ δ : ℝ, 0 < δ → ∃ v : SymmTensor02Field AmbModel M,
          tensorL1Norm (M := M) (S.base.metric a) (U a 0 v - k) < δ ∧
            areaCovector (M := M) (S.base.metric a) (S := Sf) D (U a 0 v) ≥
              areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 2) :
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ b ∈ Set.Ico a' T, ∀ (Sf : Type uS) [TopologicalSpace Sf]
        [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf]
        [IsManifold SurfModel ∞ Sf] [IsManifold SurfModel 1 Sf]
        [CompactSpace Sf] [T2Space Sf] [ConnectedSpace Sf]
        (D : MinimalSurfaceData (M := M) (S := Sf) (S.base.metric b)),
        IsStableMinimal (M := M) (S := Sf) (S.base.metric b) D →
        appSurfaceArea (M := M) (S.base.metric b) D.iota D.locDiff D.injective ≤ A0 →
        ∀ k : SymmTensor02Field AmbModel M,
          |areaCovector (M := M) (S.base.metric b) (S := Sf) D (U b a k)| ≤
            C * tensorL1Norm (M := M) (S.base.metric a) k) ∧
    (∀ (Sf : Type uS) [TopologicalSpace Sf]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf]
      [IsManifold SurfModel ∞ Sf] [IsManifold SurfModel 1 Sf]
      [CompactSpace Sf] [T2Space Sf] [ConnectedSpace Sf]
      (D : MinimalSurfaceData (M := M) (S := Sf) (S.base.metric a)),
      ∃ v : SymmTensor02Field AmbModel M,
        ∀ b ∈ Set.Ico a' T, ∀ (Sf' : Type uS) [TopologicalSpace Sf']
          [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf']
          [IsManifold SurfModel ∞ Sf'] [IsManifold SurfModel 1 Sf']
          [CompactSpace Sf'] [T2Space Sf'] [ConnectedSpace Sf']
          (D' : MinimalSurfaceData (M := M) (S := Sf') (S.base.metric b)),
          IsStableMinimal (M := M) (S := Sf') (S.base.metric b) D' →
          appSurfaceArea (M := M) (S.base.metric b) D'.iota D'.locDiff D'.injective ≤ A0 →
            areaCovector (M := M) (S.base.metric a) (S := Sf) D (U a 0 v) -
              areaCovector (M := M) (S.base.metric b) (S := Sf') D' (U b 0 v) ≥ 1) := by
  refine ⟨⟨C_area * C_prop, mul_nonneg hCa hCp, ?_⟩, ?_⟩
  · intro b hb Sf _ _ _ _ _ _ _ D hstab hA k
    calc
      |areaCovector (M := M) (S.base.metric b) (S := Sf) D (U b a k)| ≤
          C_area * tensorL1Norm (M := M) (S.base.metric b) (U b a k) :=
        harea b hb Sf D hstab hA (U b a k)
      _ ≤ C_area * (C_prop * tensorL1Norm (M := M) (S.base.metric a) k) :=
        mul_le_mul_of_nonneg_left (hprop b hb k) hCa
      _ = C_area * C_prop * tensorL1Norm (M := M) (S.base.metric a) k := by ring
  · intro Sf _ _ _ _ _ _ _ D
    obtain ⟨k, hkpos, hksmall, happrox⟩ := hCutoff Sf D
    let M0 : ℝ := C_area * C_prop
    have hM0nonneg : 0 ≤ M0 := mul_nonneg hCa hCp
    let δ : ℝ := areaCovector (M := M) (S.base.metric a) (S := Sf) D k /
      (16 * (M0 + 1))
    have hδpos : 0 < δ := by
      unfold δ
      positivity
    obtain ⟨v, hvdist, hvearly⟩ := happrox δ hδpos
    let c : ℝ := 4 / areaCovector (M := M) (S.base.metric a) (S := Sf) D k
    have hcpos : 0 < c := by
      unfold c
      positivity
    refine ⟨c • v, ?_⟩
    intro b hb Sf' _ _ _ _ _ _ _ D' hstab hA
    have hab : a ≤ b := le_trans haa'.le hb.1
    have hcomp : U b 0 = U b a ∘ U a 0 := hU.2.2.2.1 b a 0 ha0 hab
    have hUb0 : U b 0 v = U b a (U a 0 v) := by
      rw [hcomp]
      rfl
    have hA_bound : |areaCovector (M := M) (S.base.metric b) (S := Sf') D' (U b 0 v)| ≤
        C_area * tensorL1Norm (M := M) (S.base.metric b) (U b 0 v) := by
      rw [hUb0]
      exact harea b hb Sf' D' hstab hA (U b a (U a 0 v))
    have hprop_bound : tensorL1Norm (M := M) (S.base.metric b) (U b 0 v) ≤
        C_prop * tensorL1Norm (M := M) (S.base.metric a) (U a 0 v) := by
      rw [hUb0]
      exact hprop b hb (U a 0 v)
    have htri : tensorL1Norm (M := M) (S.base.metric a) (U a 0 v) ≤
        tensorL1Norm (M := M) (S.base.metric a) k +
          tensorL1Norm (M := M) (S.base.metric a) (U a 0 v - k) := by
      calc
        tensorL1Norm (M := M) (S.base.metric a) (U a 0 v) =
            tensorL1Norm (M := M) (S.base.metric a) (k + (U a 0 v - k)) := by
          congr 1
          abel
        _ ≤ tensorL1Norm (M := M) (S.base.metric a) k +
              tensorL1Norm (M := M) (S.base.metric a) (U a 0 v - k) :=
          hNormTriangle _ _ _
    have hdistle : tensorL1Norm (M := M) (S.base.metric a) (U a 0 v - k) ≤ δ :=
      le_of_lt hvdist
    have hnormle : tensorL1Norm (M := M) (S.base.metric a) (U a 0 v) ≤
        tensorL1Norm (M := M) (S.base.metric a) k + δ := by
      linarith
    have hδbound : M0 * δ ≤ areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 8 := by
      have hden : 0 < M0 + 1 := by positivity
      have hratio : M0 / (M0 + 1) ≤ 1 := by
        rw [div_le_one hden]
        linarith
      calc
        M0 * δ = (M0 / (M0 + 1)) *
            (areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 16) := by
          unfold δ
          field_simp [hden.ne']
        _ ≤ 1 * (areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 16) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
        _ ≤ areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 8 := by
          nlinarith [hkpos]
    have hAbs : |areaCovector (M := M) (S.base.metric b) (S := Sf') D' (U b 0 v)| <
        areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 4 := by
      calc
        |areaCovector (M := M) (S.base.metric b) (S := Sf') D' (U b 0 v)| ≤
            C_area * tensorL1Norm (M := M) (S.base.metric b) (U b 0 v) := hA_bound
        _ ≤ C_area * (C_prop * tensorL1Norm (M := M) (S.base.metric a) (U a 0 v)) :=
          mul_le_mul_of_nonneg_left hprop_bound hCa
        _ = M0 * tensorL1Norm (M := M) (S.base.metric a) (U a 0 v) := by
          unfold M0
          ring
        _ ≤ M0 * (tensorL1Norm (M := M) (S.base.metric a) k + δ) :=
          mul_le_mul_of_nonneg_left hnormle hM0nonneg
        _ = M0 * tensorL1Norm (M := M) (S.base.metric a) k + M0 * δ := by ring
        _ < areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 8 +
              areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 8 := by
          nlinarith [hksmall, hδbound]
        _ = areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 4 := by ring
    have hlater_le : areaCovector (M := M) (S.base.metric b) (S := Sf') D' (U b 0 v) ≤
        areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 4 :=
      (abs_le.mp hAbs.le).2
    have hdiff : areaCovector (M := M) (S.base.metric a) (S := Sf) D (U a 0 v) -
        areaCovector (M := M) (S.base.metric b) (S := Sf') D' (U b 0 v) ≥
        areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 4 := by
      linarith
    have hUa : U a 0 (c • v) = c • U a 0 v := hU.2.1 0 a c v
    have hUb : U b 0 (c • v) = c • U b 0 v := hU.2.1 0 b c v
    rw [hUa, hUb,
      areaCovector_smul (S.base.metric a) Sf D c (U a 0 v),
      areaCovector_smul (S.base.metric b) Sf' D' c (U b 0 v)]
    have hc : c * (areaCovector (M := M) (S.base.metric a) (S := Sf) D k / 4) = 1 := by
      unfold c
      field_simp [hkpos.ne']
    nlinarith


/-- Conditional two-sided form of `prop:finite-area-defects`: the statement follows from the
explicit construction/invertibility input `FiniteAreaIFTInput`.  This is **not** a fixed
statement: it assumes the construction, and the one-sided `factor = 2` case is not encoded. -/
def PropFiniteAreaDefectsStatementTwoSided : Prop :=
  FiniteAreaIFTInput.{uF, vF} → PropFiniteAreaDefectsStatement.{uF, vF}

/-- The conditional two-sided form, proved by `propFiniteAreaDefects_of_ift`. -/
theorem propFiniteAreaDefectsStatementTwoSided : PropFiniteAreaDefectsStatementTwoSided :=
  propFiniteAreaDefects_of_ift


end GenericTypeI
