import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s18 : Sector := tomaSector% "datos/U-s18.sec"
private theorem s18f0 : s18.bien maestro := by decide +kernel
private theorem s18f1 : s18.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s18f2 : s18.busca maestro s18.grupo.t.a s18.grupo.d.a s18.grupo.a := by decide +kernel
private theorem s18f3 : s18.busca maestro s18.grupo.t.b s18.grupo.d.b s18.grupo.l := by decide +kernel
private theorem s18f4 : s18.busca maestro s18.grupo.t.c s18.grupo.d.c s18.grupo.c := by decide +kernel
private theorem s18f5 : enlaza maestro s18.grupo.t s18.grupo.d 1 s18.grupo.u := by decide +kernel
private theorem s18f6 : enlaza maestro s18.grupo.t s18.grupo.d 2 s18.grupo.v := by decide +kernel
private theorem s18f7 : enlaza maestro s18.grupo.t s18.grupo.d 3 s18.grupo.w := by decide +kernel
private theorem s18f8 : exporta maestro s18.grupo.k s18.grupo.t s18.grupo.p := by decide +kernel

private theorem control18 : Completa maestro s18 :=
  ⟨s18f0,s18f1,s18f2,s18f3,s18f4,s18f5,s18f6,s18f7,s18f8⟩

noncomputable def bloque18 : Lote := ⟨s18.grupo.k,s18.grupo.p⟩
theorem valida18 : Lote.vale maestro bloque18 := control18.serie
#print axioms valida18

end Particion592.Nucleo.Superior
