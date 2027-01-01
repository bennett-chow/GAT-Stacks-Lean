/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopClosureZero
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorBounds
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopInverseCharacterization
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationSubadditivity
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorProduct
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorInverseArgument
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorInverse
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopIteratedLaws
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationLaws

/-! # Rotation bootstrap through actual controlled generation

One previous controlled closure supplies lower commutators and finite-depth
vanishing. Actual product and inverse identities propagate this property
through the generation derivation. The quantitative rotation gap is a separate
input; centrality of the enlarged closure is proved, not assumed.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- Adjoining seeds whose commutators lie in a previous controlled closure
preserves small rotation and the same lower-commutator property throughout the
actual generated closure. The rotation-gap implication is explicitly conditional
at depth n+1; no global normal subgroup or group operation is assumed. -/
theorem intrinsicShortLoopClosure_rotation_bootstrap
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (he0 : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
    (hcomp : ∀ y ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner y v v ∧ G.inner y v v ≤ 2 * ‖v‖ ^ 2)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    {σ : ℝ} (hσ : 0 < σ) (hKσ : K ≤ σ ^ 2)
    {ρ : ℝ} (hρ : 0 < ρ) (hbudget : 20 * ρ < R) (hweight : σ * ρ ≤ 1 / 1000)
    {θ : ℝ} (hθ : 0 < θ) (hrotation : 2 * θ + 108 * K * ρ ^ 2 < σ * ρ)
    (n : ℕ) (S₀ S : Set (IntrinsicShortLoop g hEnorm p R)) :
    let hRpos : 0 < R := by linarith
    let C := intrinsicShortLoopClosure g hEnorm p hloc hRpos ρ
    let T := C S₀
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    let δ := fun a => ‖(A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
    (∀ a ∈ T, ∀ b, m b < σ * ρ → ∀ k,
      IsIntrinsicShortLoopCommutator g hEnorm p hloc b a k → k ∈ T) →
    (∀ a ∈ T, ∀ b, m b < σ * ρ → ∀ k,
      IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b n k → (k : E) = 0) →
    (∀ b, m b < σ * ρ →
      (∀ a, m a < σ * ρ → ∀ k,
        IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b (n + 1) k → (k : E) = 0) →
      δ b < θ) →
    (∀ a ∈ S, m a < σ * ρ ∧ ∀ b, m b < σ * ρ → ∀ k,
      IsIntrinsicShortLoopCommutator g hEnorm p hloc b a k → k ∈ T) →
    ∀ a ∈ C S, m a < σ * ρ ∧ δ a < θ ∧ ∀ b, m b < σ * ρ → ∀ k,
      IsIntrinsicShortLoopCommutator g hEnorm p hloc b a k → k ∈ T := by
  dsimp only
  have hRpos : 0 < R := by linarith
  let C := intrinsicShortLoopClosure g hEnorm p hloc hRpos ρ
  let T := C S₀
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let δ := fun a => ‖(A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
  intro hnormal hnil hgap hseed a ha
  change ∀ x ∈ T, ∀ y, m y < σ * ρ → ∀ k,
    IsIntrinsicShortLoopCommutator g hEnorm p hloc y x k → k ∈ T at hnormal
  change ∀ x ∈ T, ∀ y, m y < σ * ρ → ∀ k,
    IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc x y n k → (k : E) = 0 at hnil
  change ∀ y, m y < σ * ρ →
    (∀ x, m x < σ * ρ → ∀ k,
      IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc x y (n + 1) k → (k : E) = 0) →
    δ y < θ at hgap
  let P (x : IntrinsicShortLoop g hEnorm p R) : Prop :=
    m x < σ * ρ ∧ δ x < θ ∧ ∀ y, m y < σ * ρ → ∀ k,
      IsIntrinsicShortLoopCommutator g hEnorm p hloc y x k → k ∈ T
  have hσρ : 0 < σ * ρ := mul_pos hσ hρ
  have hlength_bound (x : IntrinsicShortLoop g hEnorm p R) : σ * ‖(x : E)‖ ≤ m x := by
    dsimp only [m, intrinsicShortLoopSize]
    rw [Real.sqrt_sq hσ.le]
    exact le_max_right _ _
  have hlength (x : IntrinsicShortLoop g hEnorm p R) (hx : m x < σ * ρ) : ‖(x : E)‖ < ρ :=
    (mul_lt_mul_iff_right₀ hσ).mp ((hlength_bound x).trans_lt hx)
  have hbounds (x y k : IntrinsicShortLoop g hEnorm p R)
      (hx : m x < σ * ρ) (hy : m y < σ * ρ)
      (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc x y k) :
      m k < σ * ρ ∧ ‖(k : E)‖ ≤ ρ / 4 := by
    obtain ⟨_, hmin, hn⟩ := hk.small_bounds g hEnorm hK hsec p hR hloc
      G e he ho hframe hmetric he0 hcomp hrad hσ hKσ hρ.le hbudget hweight hx.le hy.le
    have hh : m k ≤ (1 / 4 : ℝ) * m x :=
      hmin.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    exact ⟨by linarith, hn⟩
  have hexists (x y : IntrinsicShortLoop g hEnorm p R)
      (hx : m x < σ * ρ) (hy : m y < σ * ρ) :
      ∃ k : IntrinsicShortLoop g hEnorm p R,
        IsIntrinsicShortLoopCommutator g hEnorm p hloc x y k ∧
          m k < σ * ρ ∧ ‖(k : E)‖ ≤ ρ / 4 := by
    obtain ⟨k, hk, _⟩ := exists_intrinsicShortLoop_commutator_small
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
      hρ.le hbudget hweight x y hx.le hy.le
    exact ⟨k, hk, hbounds x y k hx hy hk⟩
  have hswap (x : IntrinsicShortLoop g hEnorm p R) (hx : m x < σ * ρ)
      (hc : ∀ y, m y < σ * ρ → ∀ k,
        IsIntrinsicShortLoopCommutator g hEnorm p hloc y x k → k ∈ T)
      (y : IntrinsicShortLoop g hEnorm p R) (hy : m y < σ * ρ)
      (k : IntrinsicShortLoop g hEnorm p R)
      (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc x y k) : k ∈ T := by
    obtain ⟨l, hl, _, hln⟩ := hexists y x hy hx
    have hlT := hc y hy l hl
    have hkn := (hbounds x y k hx hy hk).2
    obtain ⟨hn, hlk, hkl⟩ := hl.swap_inverse g hEnorm p hloc hk (by
      linarith [hlength x hx, hlength y hy])
    exact intrinsicShortLoop_inverse_mem_closure g hEnorm p hloc hRpos ρ hlT hn
      (by linarith) hlk hkl
  have hupgrade (x : IntrinsicShortLoop g hEnorm p R) (hx : m x < σ * ρ)
      (hc : ∀ y, m y < σ * ρ → ∀ k,
        IsIntrinsicShortLoopCommutator g hEnorm p hloc y x k → k ∈ T) : δ x < θ := by
    apply hgap x hx
    intro y hy k hk
    obtain ⟨c, hfirst, htail⟩ :=
      (isIntrinsicShortLoopIteratedCommutator_succ_iff g hEnorm p hloc y x k n).mp hk
    exact hnil c (hc y hy c hfirst) x hx k htail
  have hδsize (x : IntrinsicShortLoop g hEnorm p R) :
      intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric 0 x = δ x := by
    simp only [intrinsicShortLoopSize, Real.sqrt_zero, zero_mul,
      max_eq_left (norm_nonneg _), δ, A]
  have hunit : P (intrinsicShortLoopUnit g hEnorm p hRpos) := by
    let z := intrinsicShortLoopUnit g hEnorm p hRpos
    have hAz : (A z).toContinuousLinearMap = ContinuousLinearMap.id ℝ E := by
      ext v
      change intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
        (intrinsicShortLoopUnit g hEnorm p hRpos) v = v
      rw [intrinsicShortLoopRotation_unit g hEnorm p hloc G e ho hmetric hRpos]
      rfl
    have hmz : m z = 0 := by
      change max ‖(A z).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
        (Real.sqrt (σ ^ 2) * ‖(z : E)‖) = 0
      simp only [hAz, sub_self, norm_zero, show (z : E) = 0 from rfl, mul_zero, max_self]
    have hδz : δ z = 0 := by simp only [δ, hAz, sub_self, norm_zero]
    change m z < σ * ρ ∧ δ z < θ ∧ _
    refine ⟨by simpa only [hmz] using hσρ, by simpa only [hδz] using hθ, ?_⟩
    intro y _ k hk
    have hk0 := hk.eq_zero_of_unit_right g hEnorm p hloc hRpos
    have heq : k = z := Subtype.ext hk0
    rw [heq]
    exact intrinsicShortLoopUnit_mem_closure g hEnorm p hloc hRpos ρ S₀
  change P a
  apply intrinsicShortLoopClosure_induction g hEnorm p hloc hRpos ρ hunit ?_ ?_ ?_ ha
  · intro x hx
    obtain ⟨hxm, hxc⟩ := hseed x hx
    exact ⟨hxm, hupgrade x hxm hxc, hxc⟩
  · intro x z _ hx hn _ hleft hright
    obtain ⟨hxm, hxδ, hxc⟩ := hx
    have hxn := hlength x hxm
    have hsize := intrinsicShortLoopSize_of_inverse g hEnorm p hloc G e ho hmetric
      he he0 hrad x z hn hleft (by linarith) (σ ^ 2)
    have hzm : m z < σ * ρ := hsize.trans_lt hxm
    have hsize0 := intrinsicShortLoopSize_of_inverse g hEnorm p hloc G e ho hmetric
      he he0 hrad x z hn hleft (by linarith) 0
    rw [hδsize, hδsize] at hsize0
    refine ⟨hzm, hsize0.trans_lt hxδ, ?_⟩
    intro y hy k hk
    obtain ⟨c, hc, hcm, hcn⟩ := hexists x y hxm hy
    have hcT := hswap x hxm hxc y hy c hc
    obtain ⟨j, hj, _, hjn⟩ := hexists z c hzm hcm
    have hjT := hnormal c hcT z hzm j hj
    have hjc : ‖(j : E)‖ + ‖(c : E)‖ < R := by linarith
    let r := intrinsicShortLoopMul g hEnorm p hloc j c hjc
    have hrn := intrinsicShortLoopMul_norm_le g hEnorm p hloc j c hjc
    have hrT : r ∈ T := intrinsicShortLoopMul_mem_closure g hEnorm p hloc hRpos ρ
      hjT hcT hjc (by linarith)
    have hkeq : k = r := Subtype.ext (intrinsicShortLoop_commutator_inverse_argument
      g hEnorm p hloc hρ.le hbudget x z y c j k hxn.le (hlength y hy).le
      (by linarith) hn hleft hright hc hj hk)
    exact hkeq ▸ hrT
  · intro x y hxy _ hx _ hy hshort
    obtain ⟨hxm, hxδ, hxc⟩ := hx
    obtain ⟨hym, hyδ, hyc⟩ := hy
    let t := intrinsicShortLoopMul g hEnorm p hloc x y hxy
    have hxn := hlength x hxm
    have hyn := hlength y hym
    have htδ : δ t < σ * ρ := by
      have hh := norm_intrinsicShortLoopRotation_mul_sub_id_le
        g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad x y hxy (by linarith)
      change δ t ≤ δ x + δ y + 108 * K * ‖(x : E)‖ * ‖(y : E)‖ at hh
      have hc : 108 * K * ‖(x : E)‖ * ‖(y : E)‖ ≤ 108 * K * ρ ^ 2 := by
        calc
          _ ≤ 108 * K * ρ * ρ := by gcongr
          _ = _ := by ring
      linarith
    have htm : m t < σ * ρ := by
      change max (δ t) (Real.sqrt (σ ^ 2) * ‖(t : E)‖) < _
      rw [Real.sqrt_sq hσ.le]
      exact max_lt_iff.mpr ⟨htδ, mul_lt_mul_of_pos_left hshort hσ⟩
    have htc : ∀ z, m z < σ * ρ → ∀ k,
        IsIntrinsicShortLoopCommutator g hEnorm p hloc z t k → k ∈ T := by
      intro z hz k hk
      obtain ⟨c, hc, _, hcn⟩ := hexists z x hz hxm
      obtain ⟨d, hd, hdm, hdn⟩ := hexists z y hz hym
      have hcT := hxc z hz c hc
      have hdT := hyc z hz d hd
      obtain ⟨e', he', _, hen⟩ := hexists x d hxm hdm
      have heT := hnormal d hdT x hxm e' he'
      have hed : ‖(e' : E)‖ + ‖(d : E)‖ < R := by linarith
      let r := intrinsicShortLoopMul g hEnorm p hloc e' d hed
      have hrn := intrinsicShortLoopMul_norm_le g hEnorm p hloc e' d hed
      have hrT : r ∈ T := intrinsicShortLoopMul_mem_closure g hEnorm p hloc hRpos ρ
        heT hdT hed (by linarith)
      have hcr : ‖(c : E)‖ + ‖(r : E)‖ < R := by linarith
      have hresult : intrinsicShortLoopMul g hEnorm p hloc c r hcr ∈ T :=
        intrinsicShortLoopMul_mem_closure g hEnorm p hloc hRpos ρ hcT hrT hcr (by
          have hh := intrinsicShortLoopMul_norm_le g hEnorm p hloc c r hcr
          linarith)
      have hkeq : k = intrinsicShortLoopMul g hEnorm p hloc c r hcr :=
        Subtype.ext (intrinsicShortLoop_commutator_mul g hEnorm p hloc hρ.le hbudget
          x y z c d e' k hxn.le hyn.le (hlength z hz).le (by linarith) (by linarith)
          hxy hc hd he' hk)
      exact hkeq ▸ hresult
    exact ⟨htm, hupgrade t htm htc, htc⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
