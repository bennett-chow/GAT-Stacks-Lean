/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IntegralCurve.Flow

/-! # Smooth maximal characteristic flow for a time-dependent field on a compact time band -/
noncomputable section
open Set Bundle Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- A smooth change of time fixes the specified band and takes all values in the larger
open interval. It allows an autonomous suspension without extending a field through
the ends of its original smoothness interval. -/
theorem exists_smooth_time_into_interval_fixing_band {l a b u : ℝ} (la : l < a)
    (ab : a ≤ b) (bu : b < u) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ range θ ⊆ Ioo l u ∧ EqOn θ id (Icc a b) := by
  have sub : Icc a b ⊆ Ioo l u := fun t ht => ⟨la.trans_le ht.1,ht.2.trans_lt bu⟩
  obtain ⟨χ,smooth,unit,supp,one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_Ioo isClosed_Icc sub
  let θ (r : ℝ) := χ r * r + (1-χ r)*a
  refine ⟨θ,(smooth.mul contDiff_id).add ((contDiff_const.sub smooth).mul contDiff_const),?_,?_⟩
  · rintro _ ⟨r,rfl⟩
    by_cases hr : r ∈ Ioo l u
    · exact (convex_Ioo l u) hr (sub (left_mem_Icc.mpr ab)) (unit ⟨r,rfl⟩).1
        (sub_nonneg.mpr (unit ⟨r,rfl⟩).2) (by ring)
    · have off : χ r = 0 := Function.notMem_support.mp (supp.symm ▸ hr)
      simpa [θ,off] using sub (left_mem_Icc.mpr ab)
  · intro r hr
    simp [θ,(one r).mp hr]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- Over a band the maximal flow of a smooth suspension is jointly smooth in the
initial point and elapsed time. The spatial velocity is the original field throughout
the band, and the first component of the velocity is one everywhere. -/
theorem smooth_characteristic_suspension_on_time_band (V : ℝ → (x : M) → TangentSpace I x)
    {l a b u : ℝ} (la : l < a) (ab : a ≤ b) (bu : b < u)
    (smooth : ContMDiffOn (𝓘(ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M => (⟨p.2,V p.1 p.2⟩ : TangentBundle I M)) (Ioo l u ×ˢ univ)) :
    ∃ Z : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p,
      (∀ p, (Z p).1 = 1) ∧ (∀ r ∈ Icc a b, ∀ x, (Z (r,x)).2 = V r x) ∧
      ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
        (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) ∧
      IsOpen (TauCeti.maximalIntegralCurveFlowDomain Z) ∧
      ContMDiffOn ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) ∞
        (fun p : (ℝ × M) × ℝ => maximalIntegralCurve Z p.1 p.2)
        (TauCeti.maximalIntegralCurveFlowDomain Z) := by
  obtain ⟨θ,hθ,range,fixes⟩ := exists_smooth_time_into_interval_fixing_band la ab bu
  let Z (p : ℝ × M) : TangentSpace (𝓘(ℝ).prod I) p := (1,V (θ p.1) p.2)
  have time : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ).tangent ∞
      (fun p : ℝ × M => (⟨p.1,(1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) := by
    intro p
    apply contMDiffAt_totalSpace.mpr
    exact ⟨contMDiffAt_fst,by simpa using contMDiffAt_const (c := (1 : ℝ))⟩
  have space : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M => (⟨p.2,V (θ p.1) p.2⟩ : TangentBundle I M)) := by
    intro p
    have mem : (θ p.1,p.2) ∈ Ioo l u ×ˢ (univ : Set M) := ⟨range ⟨p.1,rfl⟩,mem_univ p.2⟩
    exact (smooth.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds mem)).comp p
        (((hθ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt)
  have hs : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) :=
    contMDiff_equivTangentBundleProd_symm.comp (time.prodMk space)
  exact ⟨Z,fun _ => rfl,fun r hr x => congrArg (fun q => V q x) (fixes hr),hs,
    TauCeti.isOpen_maximalIntegralCurveFlowDomain (hs.of_le (by simp)),
    TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) hs⟩

end RicciFlow.VolumeDichotomy
