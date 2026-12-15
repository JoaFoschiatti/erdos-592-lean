import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s40 : Sector := tomaSector% "datos/U-s40.sec"
private theorem s40f0 : s40.bien maestro := by decide +kernel
private theorem s40f1 : s40.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s40f2 : s40.busca maestro s40.grupo.t.a s40.grupo.d.a s40.grupo.a := by decide +kernel
private theorem s40f3 : s40.busca maestro s40.grupo.t.b s40.grupo.d.b s40.grupo.l := by decide +kernel
private theorem s40f4 : s40.busca maestro s40.grupo.t.c s40.grupo.d.c s40.grupo.c := by decide +kernel
private theorem s40f5 : enlaza maestro s40.grupo.t s40.grupo.d 1 s40.grupo.u := by decide +kernel
private theorem s40f6 : enlaza maestro s40.grupo.t s40.grupo.d 2 s40.grupo.v := by decide +kernel
private theorem s40f7 : enlaza maestro s40.grupo.t s40.grupo.d 3 s40.grupo.w := by decide +kernel
private theorem s40f8 : exporta maestro s40.grupo.k s40.grupo.t s40.grupo.p := by decide +kernel

private theorem control40 : Completa maestro s40 :=
  ⟨s40f0,s40f1,s40f2,s40f3,s40f4,s40f5,s40f6,s40f7,s40f8⟩

noncomputable def bloque40 : Lote := ⟨s40.grupo.k,s40.grupo.p⟩
theorem valida40 : Lote.vale maestro bloque40 := control40.serie
#print axioms valida40

end Particion592.Nucleo.Superior
