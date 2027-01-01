import IndexTheory.Geometry.CollarOmegaPlus
import IndexTheory.Geometry.CylindricalEnd

/-!
# Transporting the signature operator to the product end

* `exteriorDerivative_apply_eq_of_eventually`: `d` is local — forms that agree near `x` have the
  same exterior derivative at `x`.
* `CylindricalEnd.PullAt w α p`: the value of `w` at `p ∈ Y × ℝ` is the pullback of the value of
  `α` at `e(p)`. It is preserved by all Hodge stars on `u ≥ 0`, by `d` and the codifferentials on
  `u > 0`, hence by the signature operator `D` and by `τ`.
* `CylindricalEnd.exists_minus_model`: a form `ψ ∈ Ω⁻(U)` gives `ψ̃ ∈ Ω⁻(Y × ℝ)` (product metric,
  time-first orientation) equal to `e^*ψ` on `u > 0`, with `Dψ̃ = e^*(Dψ)` there.
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

section Locality

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] {k : ℕ}

/-- **Locality of `d`**: forms agreeing near `x` have the same exterior derivative at `x`. -/
theorem exteriorDerivative_apply_eq_of_eventually [BoundarylessManifold IM M]
    {α β : DifferentialForm IM M k} {x : M} (h : ∀ᶠ z in 𝓝 x, α z = β z) :
    DifferentialForm.exteriorDerivative α x = DifferentialForm.exteriorDerivative β x := by
  have hxi := BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := x)
  have e1 := DifferentialForm.exteriorDerivative_localRepresentation α (x₀ := x)
    (mem_extChartAt_source x) hxi
  have e2 := DifferentialForm.exteriorDerivative_localRepresentation β (x₀ := x)
    (mem_extChartAt_source x) hxi
  have hF : (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ (Bundle.Trivial M ℝ)) x
        ⟨(extChartAt IM x).symm y, α ((extChartAt IM x).symm y)⟩).2) =ᶠ[𝓝 (extChartAt IM x x)]
      (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ (Bundle.Trivial M ℝ)) x
        ⟨(extChartAt IM x).symm y, β ((extChartAt IM x).symm y)⟩).2) := by
    have hc := continuousAt_extChartAt_symm (I := IM) x
    have h' : ∀ᶠ z in 𝓝 ((extChartAt IM x).symm (extChartAt IM x x)), α z = β z := by
      rwa [extChartAt_to_inv]
    filter_upwards [hc.eventually h'] with y hy
    rw [hy]
  have hext : extDeriv (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ (Bundle.Trivial M ℝ)) x
        ⟨(extChartAt IM x).symm y, α ((extChartAt IM x).symm y)⟩).2) (extChartAt IM x x) =
      extDeriv (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ (Bundle.Trivial M ℝ)) x
        ⟨(extChartAt IM x).symm y, β ((extChartAt IM x).symm y)⟩).2) (extChartAt IM x x) := by
    unfold extDeriv
    rw [hF.fderiv_eq]
  rw [hext, ← e2] at e1
  have hb := mem_baseSet_trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
      (Bundle.Trivial M ℝ)) x
  have i1 := (trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
      (Bundle.Trivial M ℝ)) x).symm_apply_apply_mk hb
    (DifferentialForm.exteriorDerivativeAtInterior α x hxi)
  have i2 := (trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
      (Bundle.Trivial M ℝ)) x).symm_apply_apply_mk hb
    (DifferentialForm.exteriorDerivativeAtInterior β x hxi)
  rw [e1] at i1
  exact i1.symm.trans i2

end Locality

section EndTransport

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

local notation "ΩU" k => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k

namespace CylindricalEnd

/-- The value of `w` at `p` is the pullback along the end of the value of `α` at `e(p)`. -/
def PullAt (C : CylindricalEnd U Y g o h oY) {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (α : ΩU k) (p : Y × ℝ) : Prop :=
  w p = (α (C.toFun p)).compContinuousLinearMap (C.deriv p).toContinuousLinearMap

variable (C : CylindricalEnd U Y g o h oY)

theorem pullAt_pullback {k : ℕ} (α : ΩU k) (p : Y × ℝ) :
    C.PullAt (DifferentialForm.pullback C.toFun C.contMDiff α) α p := by
  unfold PullAt
  rw [DifferentialForm.pullback_apply]
  congr 1
  ext v
  exact (C.deriv_apply p v).symm

theorem PullAt.add {k : ℕ} {w w' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} {α α' : ΩU k} {p : Y × ℝ} (h1 : C.PullAt w α p)
    (h2 : C.PullAt w' α' p) : C.PullAt (w + w') (α + α') p := by
  unfold PullAt at *
  rw [DifferentialForm.add_apply, DifferentialForm.add_apply, h1, h2]
  rfl

theorem PullAt.neg {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} {α : ΩU k} {p : Y × ℝ} (h1 : C.PullAt w α p) :
    C.PullAt (-w) (-α) p := by
  unfold PullAt at *
  rw [DifferentialForm.neg_apply, DifferentialForm.neg_apply, h1]
  rfl

theorem PullAt.sub {k : ℕ} {w w' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} {α α' : ΩU k} {p : Y × ℝ} (h1 : C.PullAt w α p)
    (h2 : C.PullAt w' α' p) : C.PullAt (w - w') (α - α') p := by
  unfold PullAt at *
  rw [DifferentialForm.sub_apply, DifferentialForm.sub_apply, h1, h2]
  rfl

theorem PullAt.smul {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} {α : ΩU k} {p : Y × ℝ} (c : ℝ) (h1 : C.PullAt w α p) :
    C.PullAt (c • w) (c • α) p := by
  unfold PullAt at *
  rw [DifferentialForm.smul_apply, DifferentialForm.smul_apply, h1]
  rfl

theorem pullAt_zero {k : ℕ} (p : Y × ℝ) : C.PullAt (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (0 : ΩU k) p := by
  unfold PullAt
  rfl

theorem PullAt.eq_zero {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} {p : Y × ℝ} (h1 : C.PullAt w 0 p) : w p = 0 := by
  unfold PullAt at h1
  rw [h1]
  rfl

theorem PullAt.star0 {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0} {α : ΩU 0} {p : Y × ℝ} (hp : 0 ≤ p.2) (h1 : C.PullAt w α p) :
    C.PullAt (metricHodgeStarZeroForm4 (Collar.productMetric h) (timeFirstOrientation h oY) w) (metricHodgeStarZeroForm4 g o α) p :=
  metricHodgeStarZeroForm4_naturalAt g (Collar.productMetric h) o (timeFirstOrientation h oY) (C.deriv p) (C.isometry p hp) (C.orientation p hp)
    α w h1

theorem PullAt.star1 {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1} {α : ΩU 1} {p : Y × ℝ} (hp : 0 ≤ p.2) (h1 : C.PullAt w α p) :
    C.PullAt (metricHodgeStarOneForm (Collar.productMetric h) (timeFirstOrientation h oY) w) (metricHodgeStarOneForm g o α) p :=
  metricHodgeStarOneForm_naturalAt g (Collar.productMetric h) o (timeFirstOrientation h oY) (C.deriv p) (C.isometry p hp) (C.orientation p hp)
    α w h1

theorem PullAt.star2 {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2} {α : ΩU 2} {p : Y × ℝ} (hp : 0 ≤ p.2) (h1 : C.PullAt w α p) :
    C.PullAt (metricHodgeStarTwoForm (Collar.productMetric h) (timeFirstOrientation h oY) w) (metricHodgeStarTwoForm g o α) p :=
  metricHodgeStarTwoForm_naturalAt g (Collar.productMetric h) o (timeFirstOrientation h oY) (C.deriv p) (C.isometry p hp) (C.orientation p hp)
    α w h1

theorem PullAt.star3 {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3} {α : ΩU 3} {p : Y × ℝ} (hp : 0 ≤ p.2) (h1 : C.PullAt w α p) :
    C.PullAt (metricHodgeStarThreeForm (Collar.productMetric h) (timeFirstOrientation h oY) w) (metricHodgeStarThreeForm g o α) p :=
  metricHodgeStarThreeForm_naturalAt g (Collar.productMetric h) o (timeFirstOrientation h oY) (C.deriv p) (C.isometry p hp) (C.orientation p hp)
    α w h1

theorem PullAt.star4 {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} {α : ΩU 4} {p : Y × ℝ} (hp : 0 ≤ p.2) (h1 : C.PullAt w α p) :
    C.PullAt (metricHodgeStarFourForm (Collar.productMetric h) (timeFirstOrientation h oY) w) (metricHodgeStarFourForm g o α) p :=
  metricHodgeStarFourForm_naturalAt g (Collar.productMetric h) o (timeFirstOrientation h oY) (C.deriv p) (C.isometry p hp) (C.orientation p hp)
    α w h1

/-- `d` preserves `PullAt` on the open end `u > 0`. -/
theorem pullAt_d {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} {α : ΩU k} (h1 : ∀ q : Y × ℝ, 0 < q.2 → C.PullAt w α q)
    {p : Y × ℝ} (hp : 0 < p.2) :
    C.PullAt (DifferentialForm.exteriorDerivative w) (DifferentialForm.exteriorDerivative α) p := by
  have hev : ∀ᶠ q in 𝓝 p, w q = DifferentialForm.pullback C.toFun C.contMDiff α q := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with q hq
    exact (h1 q hq).trans (C.pullAt_pullback α q).symm
  unfold PullAt
  rw [exteriorDerivative_apply_eq_of_eventually hev,
    ← DifferentialForm.exteriorDerivative_pullback]
  exact C.pullAt_pullback _ p

/-- The codifferentials preserve `PullAt` on `u > 0`. -/
theorem pullAt_codiff1 {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1} {α : ΩU 1} (h1 : ∀ q : Y × ℝ, 0 < q.2 → C.PullAt w α q)
    {p : Y × ℝ} (hp : 0 < p.2) :
    C.PullAt (metricCodifferentialOneForm (Collar.productMetric h) (timeFirstOrientation h oY) w) (metricCodifferentialOneForm g o α) p := by
  rw [metricCodifferentialOneForm_apply, metricCodifferentialOneForm_apply]
  exact ((C.pullAt_d (fun q hq => (h1 q hq).star1 C hq.le) hp).star4 C hp.le).neg C

theorem pullAt_codiff2 {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2} {α : ΩU 2} (h1 : ∀ q : Y × ℝ, 0 < q.2 → C.PullAt w α q)
    {p : Y × ℝ} (hp : 0 < p.2) :
    C.PullAt (metricCodifferentialTwoForm (Collar.productMetric h) (timeFirstOrientation h oY) w) (metricCodifferentialTwoForm g o α) p := by
  rw [metricCodifferentialTwoForm_apply, metricCodifferentialTwoForm_apply]
  exact ((C.pullAt_d (fun q hq => (h1 q hq).star2 C hq.le) hp).star3 C hp.le).neg C

theorem pullAt_codiff3 {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3} {α : ΩU 3} (h1 : ∀ q : Y × ℝ, 0 < q.2 → C.PullAt w α q)
    {p : Y × ℝ} (hp : 0 < p.2) :
    C.PullAt (metricCodifferentialThreeForm (Collar.productMetric h) (timeFirstOrientation h oY) w) (metricCodifferentialThreeForm g o α) p := by
  rw [metricCodifferentialThreeForm_apply, metricCodifferentialThreeForm_apply]
  exact ((C.pullAt_d (fun q hq => (h1 q hq).star3 C hq.le) hp).star2 C hp.le).neg C

theorem pullAt_codiff4 {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} {α : ΩU 4} (h1 : ∀ q : Y × ℝ, 0 < q.2 → C.PullAt w α q)
    {p : Y × ℝ} (hp : 0 < p.2) :
    C.PullAt (metricCodifferentialFourForm (Collar.productMetric h) (timeFirstOrientation h oY) w) (metricCodifferentialFourForm g o α) p := by
  rw [metricCodifferentialFourForm_apply, metricCodifferentialFourForm_apply]
  exact ((C.pullAt_d (fun q hq => (h1 q hq).star4 C hq.le) hp).star1 C hp.le).neg C

/-- Componentwise `PullAt` for tuples of forms. -/
def PullAtAll (φ : (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4))
    (ψ : (ΩU 0) × (ΩU 1) × (ΩU 2) × (ΩU 3) × (ΩU 4)) (p : Y × ℝ) : Prop :=
  C.PullAt φ.1 ψ.1 p ∧ C.PullAt φ.2.1 ψ.2.1 p ∧ C.PullAt φ.2.2.1 ψ.2.2.1 p ∧
    C.PullAt φ.2.2.2.1 ψ.2.2.2.1 p ∧ C.PullAt φ.2.2.2.2 ψ.2.2.2.2 p

/-- **The signature operator commutes with the end embedding** on `u > 0`. -/
theorem pullAtAll_dirac {φ : (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4)}
    {ψ : (ΩU 0) × (ΩU 1) × (ΩU 2) × (ΩU 3) × (ΩU 4)}
    (h1 : ∀ q : Y × ℝ, 0 < q.2 → C.PullAtAll φ ψ q) {p : Y × ℝ} (hp : 0 < p.2) :
    C.PullAtAll ((signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).dirac φ) ((signatureComplex4 g o).dirac ψ) p := by
  rw [signatureComplex4_dirac_apply, signatureComplex4_dirac_apply]
  exact ⟨C.pullAt_codiff1 (fun q hq => (h1 q hq).2.1) hp,
    (C.pullAt_d (fun q hq => (h1 q hq).1) hp).add C (C.pullAt_codiff2 (fun q hq => (h1 q hq).2.2.1) hp),
    (C.pullAt_d (fun q hq => (h1 q hq).2.1) hp).add C
      (C.pullAt_codiff3 (fun q hq => (h1 q hq).2.2.2.1) hp),
    (C.pullAt_d (fun q hq => (h1 q hq).2.2.1) hp).add C
      (C.pullAt_codiff4 (fun q hq => (h1 q hq).2.2.2.2) hp),
    C.pullAt_d (fun q hq => (h1 q hq).2.2.2.1) hp⟩

/-- `τ` commutes with the end embedding on `u ≥ 0`. -/
theorem pullAtAll_tau {φ : (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4)}
    {ψ : (ΩU 0) × (ΩU 1) × (ΩU 2) × (ΩU 3) × (ΩU 4)} {p : Y × ℝ} (hp : 0 ≤ p.2)
    (h1 : C.PullAtAll φ ψ p) :
    C.PullAtAll ((signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).tau φ) ((signatureComplex4 g o).tau ψ) p := by
  rw [StarComplex4.Data.tau_apply, StarComplex4.Data.tau_apply]
  exact ⟨(h1.2.2.2.2.star4 C hp).neg C, h1.2.2.2.1.star3 C hp, h1.2.2.1.star2 C hp,
    (h1.2.1.star1 C hp).neg C, (h1.1.star0 C hp).neg C⟩

/-- **The model of an `Ω⁻` form on the end.** For `ψ ∈ Ω⁻(U)` there is `ψ̃ ∈ Ω⁻(Y × ℝ)` (product
metric, time-first orientation) whose components are the pullbacks of those of `ψ` on `u ≥ 0` and
with `Dψ̃` the pullback of `Dψ` on `u > 0`. -/
theorem exists_minus_model {ψ : (ΩU 0) × (ΩU 1) × (ΩU 2) × (ΩU 3) × (ΩU 4)}
    (hψ : ψ ∈ (signatureComplex4 g o).minus) :
    ∃ ψ' ∈ (signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).minus, (∀ q : Y × ℝ, 0 ≤ q.2 → C.PullAtAll ψ' ψ q) ∧
      ∀ q : Y × ℝ, 0 < q.2 →
        C.PullAtAll ((signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).dirac ψ') ((signatureComplex4 g o).dirac ψ) q := by
  set w : (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) × (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) :=
    (DifferentialForm.pullback C.toFun C.contMDiff ψ.1,
      DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1,
      DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1,
      DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1,
      DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.2) with hw
  have hwp : ∀ q, C.PullAtAll w ψ q := fun q =>
    ⟨C.pullAt_pullback _ q, C.pullAt_pullback _ q, C.pullAt_pullback _ q,
      C.pullAt_pullback _ q, C.pullAt_pullback _ q⟩
  set ψ' := (1 / 2 : ℝ) • (w - (signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).tau w) with hψ'
  have hmem : ψ' ∈ (signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).minus := by
    rw [StarComplex4.Data.mem_minus, hψ', map_smul, map_sub, StarComplex4.Data.tau_tau, ← smul_neg,
      neg_sub]
  have htau : (signatureComplex4 g o).tau ψ = -ψ := (signatureComplex4 g o).mem_minus.mp hψ
  have hpull : ∀ q : Y × ℝ, 0 ≤ q.2 → C.PullAtAll ψ' ψ q := by
    intro q hq
    have ht := C.pullAtAll_tau hq (hwp q)
    rw [htau] at ht
    have e : ψ = (1 / 2 : ℝ) • (ψ - -ψ) := by
      rw [sub_neg_eq_add, ← two_smul ℝ ψ, smul_smul]
      norm_num
    rw [e]
    obtain ⟨a1, a2, a3, a4, a5⟩ := hwp q
    obtain ⟨b1, b2, b3, b4, b5⟩ := ht
    exact ⟨(a1.sub C b1).smul C _, (a2.sub C b2).smul C _, (a3.sub C b3).smul C _,
      (a4.sub C b4).smul C _, (a5.sub C b5).smul C _⟩
  exact ⟨ψ', hmem, hpull, fun q hq => C.pullAtAll_dirac (fun r hr => hpull r hr.le) hq⟩

end CylindricalEnd

end EndTransport

end IndexTheory
