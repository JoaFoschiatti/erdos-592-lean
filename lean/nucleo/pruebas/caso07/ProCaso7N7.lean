import LocCaso7
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg7extra : Nat := tomaNumero% "datos/P7-7.extra"
noncomputable def pg7M : Mundo := presenta baseL 7 pg7extra

private noncomputable def pg7G : Grupo := tomaGrupo% "datos/P7-7.serie"
private theorem pg7Gf0 : pg7G.t.bien pg7M.n pg7M.w := by decide +kernel
private theorem pg7Gf1 : buscar pg7M pg7G.b pg7G.mascara pg7G.t.a pg7G.d.a pg7G.a := by decide +kernel
private theorem pg7Gf2 : buscar pg7M pg7G.b pg7G.mascara pg7G.t.b pg7G.d.b pg7G.l := by decide +kernel
private theorem pg7Gf3 : buscar pg7M pg7G.b pg7G.mascara pg7G.t.c pg7G.d.c pg7G.c := by decide +kernel
private theorem pg7Gf4 : enlaza pg7M pg7G.t pg7G.d 1 pg7G.u := by decide +kernel
private theorem pg7Gf5 : enlaza pg7M pg7G.t pg7G.d 2 pg7G.v := by decide +kernel
private theorem pg7Gf6 : enlaza pg7M pg7G.t pg7G.d 3 pg7G.w := by decide +kernel
private theorem reglaspg7G : Reglas pg7M pg7G :=
  ⟨pg7Gf0,pg7Gf1,pg7Gf2,pg7Gf3,pg7Gf4,pg7Gf5,pg7Gf6⟩

private noncomputable def pg7F : Placa := tomaPlaca% "datos/P7-7.placa"
private theorem pg7Ff0 : pg7F.normal := by decide +kernel
private theorem pg7Ff1 : sinLetras pg7F.n pg7F.nodos := by decide +kernel
private theorem pg7Ff2 : pg7F.giros := by decide +kernel
private theorem pg7Ff3 : seguidas pg7F.m pg7F.nodos pg7F.cola pg7F.reforzar := by decide +kernel
private theorem pg7Ff4 : presenteEn pg7F.n pg7F.nodos pg7F.pago pg7F.acierto := by decide +kernel
private theorem pg7Ff5 : presenteEn pg7F.n pg7F.nodos pg7F.falta pg7F.fallo := by decide +kernel
private theorem pg7Ff6 : buscar pg7M pg7G.b pg7G.mascara pg7F.idiomas pg7F.destinos pg7F.busqueda := by decide +kernel
private theorem pg7Ff7 : saltos pg7M pg7F.n pg7F.nodos pg7F.falta pg7F.idiomas pg7F.destinos := by decide +kernel
private theorem pg7Ff8 : bordes pg7M.n pg7F.n pg7G.t pg7F.nodos pg7F.pago pg7F.cola := by decide +kernel
private theorem pg7Ff9 : pg7F.publica := by decide +kernel
private theorem listapg7F : Lista pg7M pg7G pg7F :=
  ⟨pg7Ff0,pg7Ff1,pg7Ff2,pg7Ff3,pg7Ff4,pg7Ff5,pg7Ff6,pg7Ff7,pg7Ff8,pg7Ff9⟩

private noncomputable def pg7T : TablaProducto := tomaProducto% "datos/P7-7.prod"
private theorem pg7Tf0 : pg7M.w=28 := by decide +kernel
private theorem pg7Tf1 : acaba pg7M.n pg7T.t := by decide +kernel
private theorem pg7Tf2 : registro pg7M.m pg7T.inicio.cant pg7T.t pg7T.inicio.datos := by decide +kernel
private theorem pg7Tf3 : indica pg7M.m pg7T.lista pg7T.inicio.control := by decide +kernel
private theorem pg7Tf4 : carga pg7M.m pg7T.lista pg7T.t pg7T.v pg7T.completar := by decide +kernel
private theorem pg7Tf5 : buscar pg7M pg7T.b pg7T.mascara pg7T.t.a pg7T.d.x pg7T.da := by decide +kernel
private theorem pg7Tf6 : buscar pg7M pg7T.b pg7T.mascara pg7T.t.b pg7T.d.y pg7T.db := by decide +kernel
private theorem pg7Tf7 : enLetra pg7M pg7T.t pg7T.d 1 pg7T.uno := by decide +kernel
private theorem pg7Tf8 : enLetra pg7M pg7T.t pg7T.d 2 pg7T.dos := by decide +kernel
private theorem pg7Tf9 : enLetra pg7M pg7T.t pg7T.d 3 pg7T.tres := by decide +kernel
private theorem pg7Tf10 : porTres pg7M pg7T.t pg7T.v pg7T.d pg7T.separador := by decide +kernel
private theorem prodpg7T : Probada pg7M pg7T :=
  ⟨pg7Tf0,pg7Tf1,pg7Tf2,pg7Tf3,pg7Tf4,pg7Tf5,pg7Tf6,pg7Tf7,pg7Tf8,pg7Tf9,pg7Tf10⟩

private noncomputable def pg7Y0 : Coleccion Testigo := tomaTestigos% "datos/P7-7-0.ped"
private theorem okpg7Y0 : pg7Y0.todas
    (Testigo.ver columnas pg7F.carta pg7T.inicio sinGiros) := by decide +kernel

private noncomputable def pg7Y1 : Coleccion Testigo := tomaTestigos% "datos/P7-7-1.ped"
private theorem okpg7Y1 : pg7Y1.todas
    (Testigo.ver columnas pg7F.carta pg7T.inicio sinGiros) := by decide +kernel

private noncomputable def pg7Y2 : Coleccion Testigo := tomaTestigos% "datos/P7-7-2.ped"
private theorem okpg7Y2 : pg7Y2.todas
    (Testigo.ver columnas pg7F.carta pg7T.inicio sinGiros) := by decide +kernel

private noncomputable def pg7Y3 : Coleccion Testigo := tomaTestigos% "datos/P7-7-3.ped"
private theorem okpg7Y3 : pg7Y3.todas
    (Testigo.ver columnas pg7F.carta pg7T.inicio sinGiros) := by decide +kernel

private noncomputable def pg7Y4 : Coleccion Testigo := tomaTestigos% "datos/P7-7-4.ped"
private theorem okpg7Y4 : pg7Y4.todas
    (Testigo.ver columnas pg7F.carta pg7T.inicio sinGiros) := by decide +kernel

private noncomputable def pg7Y5 : Coleccion Testigo := tomaTestigos% "datos/P7-7-5.ped"
private theorem okpg7Y5 : pg7Y5.todas
    (Testigo.ver columnas pg7F.carta pg7T.inicio sinGiros) := by decide +kernel

private noncomputable def pg7Y6 : Coleccion Testigo := tomaTestigos% "datos/P7-7-6.ped"
private theorem okpg7Y6 : pg7Y6.todas
    (Testigo.ver columnas pg7F.carta pg7T.inicio sinGiros) := by decide +kernel

private noncomputable def pg7Y7 : Coleccion Testigo := tomaTestigos% "datos/P7-7-7.ped"
private theorem okpg7Y7 : pg7Y7.todas
    (Testigo.ver columnas pg7F.carta pg7T.inicio sinGiros) := by decide +kernel

noncomputable def pg7Banco : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoP pg7Y0) (bancoP pg7Y1)) (Coleccion.rama (bancoP pg7Y2) (bancoP pg7Y3))) (Coleccion.rama (Coleccion.rama (bancoP pg7Y4) (bancoP pg7Y5)) (Coleccion.rama (bancoP pg7Y6) (bancoP pg7Y7))))

theorem pg7Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg7M A 7) :
    Acredita (Excepcion A columnas) pg7Banco := by
  have a := listapg7F.menu reglaspg7G (M:=A) h
  have u := prodpg7T.correcta (M:=A) h z
  exact (acreditar (acreditar (acreditar (aceptaP z a u (no_gira _) okpg7Y0) (aceptaP z a u (no_gira _) okpg7Y1)) (acreditar (aceptaP z a u (no_gira _) okpg7Y2) (aceptaP z a u (no_gira _) okpg7Y3))) (acreditar (acreditar (aceptaP z a u (no_gira _) okpg7Y4) (aceptaP z a u (no_gira _) okpg7Y5)) (acreditar (aceptaP z a u (no_gira _) okpg7Y6) (aceptaP z a u (no_gira _) okpg7Y7))))

#print axioms pg7Verificado

end Particion592.Nucleo.Caso7
