import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s60 : Sector := tomaSector% "datos/U-s60.sec"
private theorem s60f0 : s60.bien maestro := by decide +kernel
private theorem s60f1 : s60.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s60f2 : s60.busca maestro s60.grupo.t.a s60.grupo.d.a s60.grupo.a := by decide +kernel
private theorem s60f3 : s60.busca maestro s60.grupo.t.b s60.grupo.d.b s60.grupo.l := by decide +kernel
private theorem s60f4 : s60.busca maestro s60.grupo.t.c s60.grupo.d.c s60.grupo.c := by decide +kernel
private theorem s60f5 : enlaza maestro s60.grupo.t s60.grupo.d 1 s60.grupo.u := by decide +kernel
private theorem s60f6 : enlaza maestro s60.grupo.t s60.grupo.d 2 s60.grupo.v := by decide +kernel
private theorem s60f7 : enlaza maestro s60.grupo.t s60.grupo.d 3 s60.grupo.w := by decide +kernel
private theorem s60f8 : exporta maestro s60.grupo.k s60.grupo.t s60.grupo.p := by decide +kernel

private theorem control60 : Completa maestro s60 :=
  ⟨s60f0,s60f1,s60f2,s60f3,s60f4,s60f5,s60f6,s60f7,s60f8⟩

noncomputable def bloque60 : Lote := ⟨s60.grupo.k,s60.grupo.p⟩
theorem valida60 : Lote.vale maestro bloque60 := control60.serie
#print axioms valida60

end Particion592.Nucleo.Superior
