import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s52 : Sector := tomaSector% "datos/U-s52.sec"
private theorem s52f0 : s52.bien maestro := by decide +kernel
private theorem s52f1 : s52.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s52f2 : s52.busca maestro s52.grupo.t.a s52.grupo.d.a s52.grupo.a := by decide +kernel
private theorem s52f3 : s52.busca maestro s52.grupo.t.b s52.grupo.d.b s52.grupo.l := by decide +kernel
private theorem s52f4 : s52.busca maestro s52.grupo.t.c s52.grupo.d.c s52.grupo.c := by decide +kernel
private theorem s52f5 : enlaza maestro s52.grupo.t s52.grupo.d 1 s52.grupo.u := by decide +kernel
private theorem s52f6 : enlaza maestro s52.grupo.t s52.grupo.d 2 s52.grupo.v := by decide +kernel
private theorem s52f7 : enlaza maestro s52.grupo.t s52.grupo.d 3 s52.grupo.w := by decide +kernel
private theorem s52f8 : exporta maestro s52.grupo.k s52.grupo.t s52.grupo.p := by decide +kernel

private theorem control52 : Completa maestro s52 :=
  ⟨s52f0,s52f1,s52f2,s52f3,s52f4,s52f5,s52f6,s52f7,s52f8⟩

noncomputable def bloque52 : Lote := ⟨s52.grupo.k,s52.grupo.p⟩
theorem valida52 : Lote.vale maestro bloque52 := control52.serie
#print axioms valida52

end Particion592.Nucleo.Superior
