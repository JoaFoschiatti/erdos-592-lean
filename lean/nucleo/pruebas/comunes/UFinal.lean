import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def Final : Grupo := tomaGrupo% "datos/U-fin.serie"
private theorem Finalf0 : Final.t.bien maestro.n maestro.w := by decide +kernel
private theorem Finalf1 : buscar maestro Final.b Final.mascara Final.t.a Final.d.a Final.a := by decide +kernel
private theorem Finalf2 : buscar maestro Final.b Final.mascara Final.t.b Final.d.b Final.l := by decide +kernel
private theorem Finalf3 : buscar maestro Final.b Final.mascara Final.t.c Final.d.c Final.c := by decide +kernel
private theorem Finalf4 : enlaza maestro Final.t Final.d 1 Final.u := by decide +kernel
private theorem Finalf5 : enlaza maestro Final.t Final.d 2 Final.v := by decide +kernel
private theorem Finalf6 : enlaza maestro Final.t Final.d 3 Final.w := by decide +kernel
private theorem Finalf7 : exporta maestro Final.k Final.t Final.p := by decide +kernel

private theorem examinaFinal : Certifica maestro Final :=
  ⟨Finalf0,Finalf1,Finalf2,Finalf3,Finalf4,Finalf5,Finalf6,Finalf7⟩
theorem serieFinal : Serie maestro Final.k Final.p := examinaFinal.ampliar ⟨rfl,rfl,rfl,rfl⟩
#print axioms serieFinal

end Particion592.Nucleo.Superior
