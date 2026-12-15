import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def Unir : Grupo := tomaGrupo% "datos/U-unir.serie"
private theorem Unirf0 : Unir.t.bien maestro.n maestro.w := by decide +kernel
private theorem Unirf1 : buscar maestro Unir.b Unir.mascara Unir.t.a Unir.d.a Unir.a := by decide +kernel
private theorem Unirf2 : buscar maestro Unir.b Unir.mascara Unir.t.b Unir.d.b Unir.l := by decide +kernel
private theorem Unirf3 : buscar maestro Unir.b Unir.mascara Unir.t.c Unir.d.c Unir.c := by decide +kernel
private theorem Unirf4 : enlaza maestro Unir.t Unir.d 1 Unir.u := by decide +kernel
private theorem Unirf5 : enlaza maestro Unir.t Unir.d 2 Unir.v := by decide +kernel
private theorem Unirf6 : enlaza maestro Unir.t Unir.d 3 Unir.w := by decide +kernel
private theorem Unirf7 : exporta maestro Unir.k Unir.t Unir.p := by decide +kernel

private theorem examinaUnir : Certifica maestro Unir :=
  ⟨Unirf0,Unirf1,Unirf2,Unirf3,Unirf4,Unirf5,Unirf6,Unirf7⟩
theorem serieUnir : Serie maestro Unir.k Unir.p := examinaUnir.ampliar ⟨rfl,rfl,rfl,rfl⟩
#print axioms serieUnir

end Particion592.Nucleo.Superior
