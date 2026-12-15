import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s44 : Sector := tomaSector% "datos/U-s44.sec"
private theorem s44f0 : s44.bien maestro := by decide +kernel
private theorem s44f1 : s44.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s44f2 : s44.busca maestro s44.grupo.t.a s44.grupo.d.a s44.grupo.a := by decide +kernel
private theorem s44f3 : s44.busca maestro s44.grupo.t.b s44.grupo.d.b s44.grupo.l := by decide +kernel
private theorem s44f4 : s44.busca maestro s44.grupo.t.c s44.grupo.d.c s44.grupo.c := by decide +kernel
private theorem s44f5 : enlaza maestro s44.grupo.t s44.grupo.d 1 s44.grupo.u := by decide +kernel
private theorem s44f6 : enlaza maestro s44.grupo.t s44.grupo.d 2 s44.grupo.v := by decide +kernel
private theorem s44f7 : enlaza maestro s44.grupo.t s44.grupo.d 3 s44.grupo.w := by decide +kernel
private theorem s44f8 : exporta maestro s44.grupo.k s44.grupo.t s44.grupo.p := by decide +kernel

private theorem control44 : Completa maestro s44 :=
  ⟨s44f0,s44f1,s44f2,s44f3,s44f4,s44f5,s44f6,s44f7,s44f8⟩

noncomputable def bloque44 : Lote := ⟨s44.grupo.k,s44.grupo.p⟩
theorem valida44 : Lote.vale maestro bloque44 := control44.serie
#print axioms valida44

end Particion592.Nucleo.Superior
