import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s51 : Sector := tomaSector% "datos/U-s51.sec"
private theorem s51f0 : s51.bien maestro := by decide +kernel
private theorem s51f1 : s51.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s51f2 : s51.busca maestro s51.grupo.t.a s51.grupo.d.a s51.grupo.a := by decide +kernel
private theorem s51f3 : s51.busca maestro s51.grupo.t.b s51.grupo.d.b s51.grupo.l := by decide +kernel
private theorem s51f4 : s51.busca maestro s51.grupo.t.c s51.grupo.d.c s51.grupo.c := by decide +kernel
private theorem s51f5 : enlaza maestro s51.grupo.t s51.grupo.d 1 s51.grupo.u := by decide +kernel
private theorem s51f6 : enlaza maestro s51.grupo.t s51.grupo.d 2 s51.grupo.v := by decide +kernel
private theorem s51f7 : enlaza maestro s51.grupo.t s51.grupo.d 3 s51.grupo.w := by decide +kernel
private theorem s51f8 : exporta maestro s51.grupo.k s51.grupo.t s51.grupo.p := by decide +kernel

private theorem control51 : Completa maestro s51 :=
  ⟨s51f0,s51f1,s51f2,s51f3,s51f4,s51f5,s51f6,s51f7,s51f8⟩

noncomputable def bloque51 : Lote := ⟨s51.grupo.k,s51.grupo.p⟩
theorem valida51 : Lote.vale maestro bloque51 := control51.serie
#print axioms valida51

end Particion592.Nucleo.Superior
