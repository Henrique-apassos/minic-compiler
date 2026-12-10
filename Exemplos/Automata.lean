import Automata.NFA
import Automata.DFA
import Automata.Thompson
import Automata.Subset

-- Exemplos executáveis dos autômatos (NFA, DFA, Thompson, subconjuntos, simulação).
-- Fora de `defaultTargets` de propósito: os `#eval` imprimem a cada compilação
-- do módulo e poluiriam o `lake build` do `minic-compiler`.
--
-- Rodar (sempre imprime):        lake lean Exemplos/Automata.lean
-- Rodar via build (usa cache):   lake build Exemplos

-- NFA
#eval IO.println "\n── NFA (deltaNFA) ──"
#eval IO.println "Exemplo 1"
#eval deltaNFA [((0, "a"), 1), ((1, "b"), 2)] 0 "a"  -- [1]
#eval IO.println "Exemplo 2"
#eval deltaNFA [((0, "ε"), 1), ((1, "b"), 2)] 0 "x"  -- [1]

-- DFA
#eval IO.println "\n── DFA (deltaDFA) ──"
#eval IO.println "Exemplo 3"
#eval deltaDFA [((0, "a"), 1), ((1, "b"), 2)] 0 "a"  -- 1
#eval IO.println "Exemplo 4"
#eval deltaDFA [((0, "a"), 1), ((1, "b"), 2)] 1 "b"  -- 2
#eval IO.println "Exemplo 5"
#eval deltaDFA [((0, "a"), 1), ((1, "b"), 2)] 0 "b"  -- 0 (sem transição → estado atual)

-- Thompson
#eval IO.println "\n── Thompson (regexToRawNFA) ──"
#eval IO.println "Exemplo 6: a"
#eval regexToRawNFA (Regex.literal "a")
#eval IO.println "Exemplo 7: ab"
#eval regexToRawNFA (Regex.concat (Regex.literal "a") (Regex.literal "b"))
#eval IO.println "Exemplo 8: a|b"
#eval regexToRawNFA (Regex.union (Regex.literal "a") (Regex.literal "b"))
#eval IO.println "Exemplo 9: a*"
#eval regexToRawNFA (Regex.star (Regex.literal "a"))

-- a(b|c)*
def testeRegexABC : Regex :=
  Regex.concat
    (Regex.literal "a")
    (Regex.star
      (Regex.union
        (Regex.literal "b")
        (Regex.literal "c")
      )
    )

#eval IO.println "Exemplo 10: a(b|c)*"
#eval regexToRawNFA testeRegexABC

-- Subconjuntos: a(b|c)* → DFA com alfabeto explícito
#eval IO.println "\n── Subconjuntos (constructDFA) ──"
#eval IO.println "Exemplo 11: a(b|c)*"
#eval constructDFA (regexToRawNFA testeRegexABC) ["a", "b", "c"]

-- Simulação
#eval IO.println "\n── Simulação (recordPosedgeClock, dropHeads) ──"
#eval IO.println "Exemplo 12"
#eval recordPosedgeClock [false, true, false, true, false, true] 0  -- [1, 3, 5]
#eval IO.println "Exemplo 13"
#eval dropHeads [("A", [true, false]), ("B", [false, true])]       -- [("A", [false]), ("B", [true])]
