import RicciFlow.VolumeDichotomy.PotentialNormal
import RicciFlow.VolumeDichotomy.ScalarSpatialDifferential
import DifferentialGeometry.Geometry.Metric.RicciSoliton.WeightedRicci
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! # Differentiated soliton Codazzi identity

Reference: MSM293, `tex/Chapter-02.tex`, Proposition `RmCurvature`, using
identity `Is I-4.99`; the covariant derivative also differentiates the gradient
slot. The proof of that derivative identity is adapted from the private proof
in `WeightedRicci.lean` of DifferentialGeometry revision
`10ddf1ae376ca4679fbeca5631e37de9f1a32342`, with no dependency changes.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private def rmGradSlots : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv := by decide
  right_inv := by decide

omit [SigmaCompactSpace M] in
private theorem gradientRicciSoliton_nablaRic_codazzi_field
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {σ : Real}
    (h : gradientRicciSoliton (I := I) g f σ) :
    let cov := LeviCivita (I := I) g
    let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
      simpa [cov, LeviCivita] using
        (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
          (I := I) (M := M) g)
    let Ric := metricRicci (I := I) (M := M) g
    let nablaRic := totalNabla0S (I := I) 2 cov Ric
      (totalNabla0S_regularity (I := I) 2 cov hcov Ric)
    let swapped := Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 3) 1) nablaRic
    let Rm04 := metricRm04 (I := I) (M := M) g
    let rotatedRm := Tensor0SField.domDomCongr ∞ rmGradSlots Rm04
    let gradSection := gradG (I := I) g f
    nablaRic + (-1 : Real) • swapped =
      partialEval0SField (I := I) rotatedRm gradSection := by
  let cov := LeviCivita (I := I) g
  let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
    simpa [cov, LeviCivita] using
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
  let Ric := metricRicci (I := I) (M := M) g
  let nablaRic := totalNabla0S (I := I) 2 cov Ric
    (totalNabla0S_regularity (I := I) 2 cov hcov Ric)
  let swapped := Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 3) 1) nablaRic
  let Rm13 := CovariantDerivative.rm13Section (I := I) (M := M) cov hcov
  let Rm04 := metricRm04 (I := I) (M := M) g
  let rotatedRm := Tensor0SField.domDomCongr ∞ rmGradSlots Rm04
  let gradSection := gradG (I := I) g f
  apply ContMDiffSection.ext
  intro x
  ext slots
  have hslots : slots = vec3 (I := I) (slots 0) (slots 1) (slots 2) := by
    funext q
    fin_cases q <;> rfl
  rw [hslots]
  change (nablaRic x + (-1 : Real) • swapped x)
      (vec3 (I := I) (slots 0) (slots 1) (slots 2)) =
    partialEval0SField (I := I) rotatedRm gradSection x
      (vec3 (I := I) (slots 0) (slots 1) (slots 2))
  rw [Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
    partialEval0SField_apply, tensor0S_curry_apply_cons]
  dsimp only [swapped, rotatedRm]
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  simp only [smul_eq_mul, neg_mul, one_mul]
  have hswap :
      (fun q : Fin 3 => vec3 (I := I) (slots 0) (slots 1) (slots 2)
        ((Equiv.swap (0 : Fin 3) 1) q)) =
        vec3 (I := I) (slots 1) (slots 0) (slots 2) := by
    funext q
    fin_cases q <;> rfl
  rw [hswap]
  have hrotate :
      (fun q : Fin 4 =>
        (Fin.cons (gradSection x)
          (vec3 (I := I) (slots 0) (slots 1) (slots 2)) :
            Fin 4 → TangentSpace I x) (rmGradSlots q)) =
        vec4 (I := I) (slots 0) (slots 1) (slots 2) (gradSection x) := by
    funext q
    fin_cases q <;> rfl
  rw [hrotate]
  change nablaRic x (vec3 (I := I) (slots 0) (slots 1) (slots 2)) -
      nablaRic x (vec3 (I := I) (slots 1) (slots 0) (slots 2)) =
    Rm04 x (vec4 (I := I) (slots 0) (slots 1) (slots 2) (gradSection x))
  have hcomm := gradientRicciSoliton_nablaRic_comm
    (I := I) (M := M) h x (slots 0) (slots 1) (slots 2)
  have hRm13 : rm13RealizesConnection (I := I) cov Rm13 :=
    rm13Section_realizes (I := I) (M := M) (cov := cov) (hcov := hcov)
  have hRm04 : rm04RealizesConnection (I := I) g cov Rm04 := by
    simpa [Rm04, metricRm04, cov, LeviCivita, metricCov] using
      (rm04Section_realizes (I := I) (M := M) g cov hcov)
  have hLower := rm04LowersRm13At_of_realizes
    (I := I) g cov Rm13 Rm04 hRm13 hRm04 x
  have hdu : duSec (I := I) f f.contMDiff x =
      dualToCotangent (I := I)
        ((tangentFlatLinear (I := I) g x) (gradSection x)) := by
    change differential1FormFun (I := I) f x =
      dualToCotangent (I := I)
        ((tangentFlatLinear (I := I) g x) (gradFun (I := I) g f x))
    exact differential1FormFun_eq_metric_dual_gradientFun (I := I) g f x
  rw [hdu] at hcomm
  have hlower := hLower (slots 0) (slots 1) (slots 2) (gradSection x)
  simpa [cov, hcov, Ric, nablaRic, Rm13, Rm04] using hcomm.trans hlower.symm

omit [SigmaCompactSpace M] in
omit [SigmaCompactSpace M] in
private theorem soliton_differentiated_codazzi
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {σ : Real}
    (h : gradientRicciSoliton (I := I) g f σ) (x : M)
    (D X Y Z : TangentSpace I x) :
    let cov := LeviCivita (I := I) g
    let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
      simpa [cov, LeviCivita] using
        (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
          (I := I) (M := M) g)
    let Ric := metricRicci (I := I) (M := M) g
    let nablaRic := totalNabla0S (I := I) 2 cov Ric
      (totalNabla0S_regularity (I := I) 2 cov hcov Ric)
    let nabla2Ric := totalNabla0S (I := I) 3 cov nablaRic
      (totalNabla0S_regularity (I := I) 3 cov hcov nablaRic)
    let Rm04 := metricRm04 (I := I) (M := M) g
    let nablaRm04 := totalNabla0S (I := I) 4 cov Rm04
      (totalNabla0S_regularity (I := I) 4 cov hcov Rm04)
    let gradSection := gradG (I := I) g f
    nabla2Ric x (vec4 (I := I) D X Y Z) -
        nabla2Ric x (vec4 (I := I) D Y X Z) =
      nablaRm04 x (vec5 (I := I) D X Y Z (gradSection x)) +
        Rm04 x (vec4 (I := I) X Y Z (cov gradSection x D)) := by
  let cov := LeviCivita (I := I) g
  let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
    simpa [cov, LeviCivita] using
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
  let Ric := metricRicci (I := I) (M := M) g
  let nablaRic := totalNabla0S (I := I) 2 cov Ric
    (totalNabla0S_regularity (I := I) 2 cov hcov Ric)
  let nabla2Ric := totalNabla0S (I := I) 3 cov nablaRic
    (totalNabla0S_regularity (I := I) 3 cov hcov nablaRic)
  let swapped := Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 3) 1) nablaRic
  let Rm04 := metricRm04 (I := I) (M := M) g
  let nablaRm04 := totalNabla0S (I := I) 4 cov Rm04
    (totalNabla0S_regularity (I := I) 4 cov hcov Rm04)
  let rotatedRm := Tensor0SField.domDomCongr ∞ rmGradSlots Rm04
  let nablaRotatedRm := Tensor0SField.domDomCongr ∞
    (frontExtendEquiv rmGradSlots) nablaRm04
  let gradSection := gradG (I := I) g f
  obtain ⟨Dsec, hDsec⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x D
  have hNablaRic : TotalNabla0SRealizes (I := I) 3 cov nablaRic nabla2Ric :=
    totalNabla0S_realizes (I := I) 3 cov nablaRic _
  have hNablaRm : TotalNabla0SRealizes (I := I) 4 cov Rm04 nablaRm04 :=
    totalNabla0S_realizes (I := I) 4 cov Rm04 _
  have hNablaRotated : TotalNabla0SRealizes (I := I) 4 cov
      rotatedRm nablaRotatedRm := by
    simpa [rotatedRm, nablaRotatedRm] using
      (totalNabla0SRealizes_domDomCongr (I := I) cov rmGradSlots
        Rm04 nablaRm04 hNablaRm)
  have hfield := gradientRicciSoliton_nablaRic_codazzi_field
    (I := I) (M := M) h
  have hder := congrArg
    (fun A => nabla0SFun (I := I) 3 cov Dsec A x) hfield
  rw [nabla0SFun_add (I := I), nabla0SFun_smul (I := I)] at hder
  have hderEval := congrArg
    (fun A => A (vec3 (I := I) X Y Z)) hder
  have hleft :
      nabla0SFun (I := I) 3 cov Dsec nablaRic x (vec3 (I := I) X Y Z) =
        nabla2Ric x (vec4 (I := I) D X Y Z) := by
    have hreal := hNablaRic Dsec x (vec3 (I := I) X Y Z)
    rw [hDsec] at hreal
    have hcons :
        Fin.cons D (vec3 (I := I) X Y Z) =
          vec4 (I := I) D X Y Z := by
      funext q
      fin_cases q <;> rfl
    rw [hcons] at hreal
    exact hreal.symm
  have hswap :
      nabla0SFun (I := I) 3 cov Dsec swapped x (vec3 (I := I) X Y Z) =
        nabla2Ric x (vec4 (I := I) D Y X Z) := by
    have hperm := nabla0SFun_domDomCongr (I := I) cov Dsec
      (Equiv.swap (0 : Fin 3) 1) nablaRic x (vec3 (I := I) X Y Z)
    have hreal := hNablaRic Dsec x (vec3 (I := I) Y X Z)
    rw [hDsec] at hreal
    have hswapSlots :
        (vec3 (I := I) X Y Z) ∘ (Equiv.swap (0 : Fin 3) 1) =
          vec3 (I := I) Y X Z := by
      funext q
      fin_cases q <;> rfl
    have hcons :
        Fin.cons D (vec3 (I := I) Y X Z) =
          vec4 (I := I) D Y X Z := by
      funext q
      fin_cases q <;> rfl
    rw [hcons] at hreal
    rw [hperm, hswapSlots]
    exact hreal.symm
  have hrightTensor := nabla_partialEval0S (I := I) cov rotatedRm
    nablaRotatedRm hNablaRotated Dsec gradSection x
  have hright := congrArg
    (fun A => A (vec3 (I := I) X Y Z)) hrightTensor
  have hright' :
      nabla0SFun (I := I) 3 cov Dsec
          (partialEval0SField (I := I) rotatedRm gradSection) x
          (vec3 (I := I) X Y Z) =
        nablaRm04 x (vec5 (I := I) D X Y Z (gradSection x)) +
          Rm04 x (vec4 (I := I) X Y Z (cov gradSection x D)) := by
    rw [hDsec] at hright
    rw [Tensor0SSpace.add_apply, freezeFirstTwoArgs0S_apply,
      tensor0S_curry_apply_cons] at hright
    dsimp only [nablaRotatedRm, rotatedRm] at hright
    rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
      Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply] at hright
    have hfirstSlots :
        (fun q : Fin 5 =>
          metricTraceInput (I := I) D (gradSection x) (vec3 (I := I) X Y Z)
            (frontExtendEquiv rmGradSlots q)) =
          vec5 (I := I) D X Y Z (gradSection x) := by
      funext q
      fin_cases q <;> rfl
    have hsecondSlots :
        (fun q : Fin 4 =>
          (Fin.cons (cov gradSection x D) (vec3 (I := I) X Y Z) :
            Fin 4 -> TangentSpace I x) (rmGradSlots q)) =
          vec4 (I := I) X Y Z (cov gradSection x D) := by
      funext q
      fin_cases q <;> rfl
    rw [hfirstSlots, hsecondSlots] at hright
    exact hright
  change nabla2Ric x (vec4 (I := I) D X Y Z) -
      nabla2Ric x (vec4 (I := I) D Y X Z) =
    nablaRm04 x (vec5 (I := I) D X Y Z (gradSection x)) +
      Rm04 x (vec4 (I := I) X Y Z (cov gradSection x D))
  rw [Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply] at hderEval
  rw [hleft, hswap, hright'] at hderEval
  simpa only [sub_eq_add_neg, smul_eq_mul, neg_one_mul] using hderEval


omit [SigmaCompactSpace M] in
/-- Differentiating soliton Codazzi retains the derivative of the gradient slot. -/
theorem soliton_rm_derivative_gradient_eq
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (h : gradientRicciSoliton g f σ) (x : M) (D X Y Z : TangentSpace I x) :
    iterCov g 4 (metricRm04 g) 1 x ![D,X,Y,Z,gradFun g f x] =
      iterCov g 2 (metricRicci g) 2 x ![D,X,Y,Z] -
      iterCov g 2 (metricRicci g) 2 x ![D,Y,X,Z] -
      metricRm04 g x ![X,Y,Z,(LeviCivita g).toFun (gradFun g f) x D] := by
  have h := soliton_differentiated_codazzi h x D X Y Z
  have hv4 (A B C W : TangentSpace I x) : vec4 A B C W = ![A,B,C,W] := by
    funext k; fin_cases k <;> rfl
  have hv5 (A B C W U : TangentSpace I x) : vec5 A B C W U = ![A,B,C,W,U] := by
    funext k; fin_cases k <;> rfl
  simp only [hv4,hv5] at h
  change iterCov g 2 (metricRicci g) 2 x ![D,X,Y,Z] -
      iterCov g 2 (metricRicci g) 2 x ![D,Y,X,Z] =
      iterCov g 4 (metricRm04 g) 1 x ![D,X,Y,Z,gradFun g f x] +
        metricRm04 g x ![X,Y,Z,(LeviCivita g).toFun (gradFun g f) x D] at h
  linarith

end RicciFlow.VolumeDichotomy
