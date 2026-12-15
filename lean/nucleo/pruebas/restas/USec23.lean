import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s23 : Sector := tomaSector% "datos/U-s23.sec"
private theorem s23f0 : s23.bien maestro := by decide +kernel
private theorem s23f1 : s23.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s23f2 : s23.busca maestro s23.grupo.t.a s23.grupo.d.a s23.grupo.a := by decide +kernel
private theorem s23f3 : s23.busca maestro s23.grupo.t.b s23.grupo.d.b s23.grupo.l := by decide +kernel
private theorem s23f4 : s23.busca maestro s23.grupo.t.c s23.grupo.d.c s23.grupo.c := by decide +kernel
private theorem s23f5 : enlaza maestro s23.grupo.t s23.grupo.d 1 s23.grupo.u := by decide +kernel
private theorem s23f6 : enlaza maestro s23.grupo.t s23.grupo.d 2 s23.grupo.v := by decide +kernel
private theorem s23f7 : enlaza maestro s23.grupo.t s23.grupo.d 3 s23.grupo.w := by decide +kernel
private theorem s23f8 : exporta maestro s23.grupo.k s23.grupo.t s23.grupo.p := by decide +kernel

private theorem control23 : Completa maestro s23 :=
  ⟨s23f0,s23f1,s23f2,s23f3,s23f4,s23f5,s23f6,s23f7,s23f8⟩

noncomputable def bloque23 : Lote := ⟨s23.grupo.k,s23.grupo.p⟩
theorem valida23 : Lote.vale maestro bloque23 := control23.serie
#print axioms valida23

end Particion592.Nucleo.Superior
