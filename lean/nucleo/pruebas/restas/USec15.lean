import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s15 : Sector := tomaSector% "datos/U-s15.sec"
private theorem s15f0 : s15.bien maestro := by decide +kernel
private theorem s15f1 : s15.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s15f2 : s15.busca maestro s15.grupo.t.a s15.grupo.d.a s15.grupo.a := by decide +kernel
private theorem s15f3 : s15.busca maestro s15.grupo.t.b s15.grupo.d.b s15.grupo.l := by decide +kernel
private theorem s15f4 : s15.busca maestro s15.grupo.t.c s15.grupo.d.c s15.grupo.c := by decide +kernel
private theorem s15f5 : enlaza maestro s15.grupo.t s15.grupo.d 1 s15.grupo.u := by decide +kernel
private theorem s15f6 : enlaza maestro s15.grupo.t s15.grupo.d 2 s15.grupo.v := by decide +kernel
private theorem s15f7 : enlaza maestro s15.grupo.t s15.grupo.d 3 s15.grupo.w := by decide +kernel
private theorem s15f8 : exporta maestro s15.grupo.k s15.grupo.t s15.grupo.p := by decide +kernel

private theorem control15 : Completa maestro s15 :=
  ⟨s15f0,s15f1,s15f2,s15f3,s15f4,s15f5,s15f6,s15f7,s15f8⟩

noncomputable def bloque15 : Lote := ⟨s15.grupo.k,s15.grupo.p⟩
theorem valida15 : Lote.vale maestro bloque15 := control15.serie
#print axioms valida15

end Particion592.Nucleo.Superior
