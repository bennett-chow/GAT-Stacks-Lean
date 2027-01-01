import Continuation.SignatureJointCoefficients.ScopedChart
import Continuation.SignatureJointRescaling.Endpoint

/-! Actual radial frames on a common joint exponential chart in center-endpoint coordinates. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- One original exponential chart supports the actual positive normalized density and
a jointly smooth radial frame in center-endpoint coordinates. Every fixed-center frame germ
agrees simultaneously on all input forms with the unchanged original radial transport.
On the whole product source the frame is parallel along every radial segment. -/
theorem exists_joint_radial_alternating_parallel_frame_chart (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (f : Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ e.baseSet ∩ f.baseSet ∧ ∃ r > 0,
      ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
        χ.source = S ×ˢ Metric.ball 0 (2 * r) ∧
        (∀ z ∈ χ.source, χ z = (z.1, Φ z.1 z.2)) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ χ χ.source ∧
        ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ χ.symm χ.target ∧
        (S ×ˢ Metric.closedBall 0 r ⊆ χ.source) ∧
        (∀ z ∈ χ.source, e.symmL ℝ z.1 z.2 ∈ expDomain g z.1) ∧
        (∀ q ∈ χ.target, (χ.symm q).1 = q.1) ∧
        (∀ q ∈ χ.target, q.2 ∈ f.baseSet) ∧
        (∀ x ∈ S, (x, x) ∈ χ.target ∧ χ.symm (x, x) = (x, 0)) ∧
        (∀ z ∈ χ.source, 0 < normalizedParamDensity g (Φ z.1) z.2) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
          (fun z => normalizedParamDensity g (Φ z.1) z.2) χ.source ∧
        (∀ x ∈ S, normalizedParamDensity g (Φ x) 0 = 1) ∧
        ∃ T : M → ∀ q, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
            (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ),
          ContMDiffOn ((I.prod I).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
            (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
            (fun z => (⟨z.1.2, T z.1.1 z.1.2 z.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
              (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (χ.target ×ˢ univ) ∧
          (∀ x ∈ S, ∀ᶠ q in 𝓝 x, ∀ a,
            T x q a = radialTransportAlternatingSection g x (f.symmL ℝ x a) q) ∧
          ∀ x ∈ S, ∀ v ∈ Metric.ball (0 : E) (2 * r), ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
            MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
              (fun t : ℝ => (⟨Φ x (t • v), T x (Φ x (t • v)) a⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun y => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (Icc 0 1) ∧
            ∀ t ∈ Icc (0 : ℝ) 1,
              ((LeviCivita g).alternating k).derivAlongWithin
                (fun s : ℝ => Φ x (s • v)) (fun s => T x (Φ x (s • v)) a)
                (Icc 0 1) t = 0 := by
  dsimp only
  let κ := extChartAt I c
  let b : E × E → M := fun z => expMap g (κ.symm z.1) (e.symmL ℝ (κ.symm z.1) z.2)
  obtain ⟨Ω, hΩ, hcΩ, hbase, T, hT, -, -, hgerm, hparallel⟩ :=
    exists_joint_radial_alternating_parallel_frame g e k f hc hcf
  let C := κ.source ×ˢ (univ : Set E)
  let η : M × E → E × E := fun z => (κ z.1, z.2)
  have hκs : ContMDiffOn I 𝓘(ℝ, E) ∞ κ κ.source := by
    simpa only [κ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := c))
  have hη : ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E) ∞ η C := by
    exact (hκs.comp (contMDiffOn_fst (J := 𝓘(ℝ, E)) (s := C))
      (fun z hz => hz.1)).prodMk_space contMDiffOn_snd
  let W := C ∩ η ⁻¹' Ω
  have hW : IsOpen W := hη.continuousOn.isOpen_inter_preimage
    ((isOpen_extChartAt_source c).prod isOpen_univ) hΩ
  have hcW : (c, (0 : E)) ∈ W := ⟨⟨mem_extChartAt_source c, mem_univ _⟩, hcΩ⟩
  obtain ⟨S, hS, hcS, hSe, r, hr, χ, hs, hsub, -, hf, hsm, hi, hm, hd, hb, hz,
    -, hJpos, hJ, hJzero⟩ := exists_expMap_trivialization_density_chart_within
      g e hc isOpen_univ (mem_univ _) hW hcW
  have hzero (x : M) (hx : x ∈ S) : (x, (0 : E)) ∈ χ.source := by
    rw [hs]
    exact ⟨hx, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩
  have hSκ (x : M) (hx : x ∈ S) : x ∈ κ.source := (hsub (hzero x hx)).1.1
  have hκ (x : M) (hx : x ∈ S) : κ.symm (κ x) = x := κ.left_inv (hSκ x hx)
  have hSf (x : M) (hx : x ∈ S) : x ∈ f.baseSet := by
    have h := (hbase (η (x, 0)) (hsub (hzero x hx)).2).2.2.1
    change κ.symm (κ x) ∈ f.baseSet at h
    rwa [hκ x hx] at h
  have hqS (q : M × M) (hq : q ∈ χ.target) : q.1 ∈ S := by
    have h := (hs ▸ χ.map_target hq).1
    rwa [hb q hq] at h
  let ζ : M × M → E × E := fun q => (κ q.1, (χ.symm q).2)
  have hζ : ContMDiffOn (I.prod I) 𝓘(ℝ, E × E) ∞ ζ χ.target :=
    (hκs.comp (contMDiffOn_fst (s := χ.target))
      (fun q hq => hSκ q.1 (hqS q hq))).prodMk_space (contMDiff_snd.comp_contMDiffOn hi)
  have hζΩ (q : M × M) (hq : q ∈ χ.target) : ζ q ∈ Ω := by
    have h := (hsub (χ.map_target hq)).2
    change (κ (χ.symm q).1, (χ.symm q).2) ∈ Ω at h
    rwa [hb q hq] at h
  have hbζ (q : M × M) (hq : q ∈ χ.target) : b (ζ q) = q.2 := by
    have h := congrArg Prod.snd (χ.right_inv hq)
    rw [hf _ (χ.map_target hq)] at h
    dsimp only [b, ζ]
    rw [hκ q.1 (hqS q hq)]
    erw [hb q hq] at h
    exact h
  let T' : M → ∀ q, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) := fun x q => T (ζ (x, q))
  have htarget (q : M × M) (hq : q ∈ χ.target) : q.2 ∈ f.baseSet := by
    have h := (hbase (ζ q) (hζΩ q hq)).2.2.2.1
    change b (ζ q) ∈ f.baseSet at h
    rwa [hbζ q hq] at h
  refine ⟨S, hS, hcS, fun x hx => ⟨hSe hx, hSf x hx⟩, r, hr, χ, hs, hf, hsm, hi,
    hm, hd, hb, htarget, hz, hJpos, hJ, hJzero, T', ?_, ?_, ?_⟩
  · have harg : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
        𝓘(ℝ, (E × E) × (E [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun z : (M × M) × (E [⋀^Fin k]→L[ℝ] ℝ) => (ζ z.1, z.2))
        (χ.target ×ˢ univ) :=
      (hζ.comp (contMDiffOn_fst (J := 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
        (s := χ.target ×ˢ univ)) (fun z hz => hz.1)).prodMk_space contMDiffOn_snd
    have h := hT.comp harg (fun z hz => ⟨hζΩ z.1 hz.1, mem_univ _⟩)
    apply h.congr
    intro z hz'
    apply TotalSpace.ext (hbζ z.1 hz'.1).symm
    exact heq_of_eq rfl
  · intro x hx
    have hxΩ : (κ x, (0 : E)) ∈ Ω := (hsub (hzero x hx)).2
    have hnear : ∀ᶠ q in 𝓝 x, (x, q) ∈ χ.target :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (χ.open_target.mem_nhds (hz x hx).1)
    have hlog : Tendsto (fun q : M => (χ.symm (x, q)).2) (𝓝 x) (𝓝 (0 : E)) := by
      have h := ((χ.continuousAt_symm (hz x hx).1).comp
        (continuous_const.prodMk continuous_id).continuousAt).snd.tendsto
      dsimp only [Function.comp_apply] at h
      rw [(hz x hx).2] at h
      exact h
    filter_upwards [hlog.eventually (hgerm (κ x) hxΩ), hnear] with q hq hqt
    intro a
    have heq := hq.2 a
    change T (ζ (x, q)) a = radialTransportAlternatingSection g (κ.symm (κ x))
      (f.symmL ℝ (κ.symm (κ x)) a) (b (ζ (x, q))) at heq
    erw [hκ x hx, hbζ (x, q) hqt] at heq
    exact heq
  · intro x hx v hv a
    have hstar := (convex_ball (0 : E) (2 * r)).starConvex
      (Metric.mem_ball_self (mul_pos (by norm_num) hr))
    have hsrc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (x, t • v) ∈ χ.source := by
      rw [hs]
      exact ⟨hx, hstar.smul_mem hv ht.1 ht.2⟩
    have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (κ x, t • v) ∈ Ω :=
      (hsub (hsrc t ht)).2
    have hp : (κ x, v) ∈ Ω := by
      simpa only [one_smul] using hseg 1 (right_mem_Icc.mpr zero_le_one)
    have hcoord (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ζ (x, expMap g x (e.symmL ℝ x (t • v))) = (κ x, t • v) := by
      have hinverse : χ.symm (x, expMap g x (e.symmL ℝ x (t • v))) = (x, t • v) := by
        rw [← hf (x, t • v) (hsrc t ht)]
        exact χ.left_inv (hsrc t ht)
      simp only [ζ, hinverse]
    have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        T' x (expMap g x (e.symmL ℝ x (t • v))) a = T (κ x, t • v) a := by
      change T (ζ (x, expMap g x (e.symmL ℝ x (t • v)))) a = _
      rw [hcoord t ht]
    obtain ⟨hmd, hpa⟩ := hparallel (κ x, v) hp hseg a
    have hpath : (fun s : ℝ => b (κ x, s • v)) =
        fun s => expMap g x (e.symmL ℝ x (s • v)) := by
      funext s
      dsimp only [b]
      rw [hκ x hx]
    refine ⟨hmd.congr (fun t ht => ?_), ?_⟩
    · apply TotalSpace.ext (congrFun hpath t).symm
      exact heq_of_eq (heq t ht)
    · intro t ht
      rw [((LeviCivita g).alternating k).derivAlongWithin_congr heq (heq t ht)]
      have hp' : ((LeviCivita g).alternating k).derivAlongWithin
          (fun s : ℝ => b (κ x, s • v)) (fun s => T (κ x, s • v) a) (Icc 0 1) t = 0 :=
        hpa t ht
      rwa [hpath] at hp'

end DifferentialGeometry.Geometry.Riemannian.Variation
