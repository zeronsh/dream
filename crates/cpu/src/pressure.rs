use crate::{Cost, Cpu};

#[derive(Clone, Copy, Default, Debug)]
pub struct Pressure {
    groups: [(u32, f64); Pressure::GROUPS],
    count: usize,
    pub slots: f64,
}
impl Pressure {
    const GROUPS: usize = 24;

    pub fn add(&mut self, c: &Cost, times: f64) {
        self.slots += c.slots as f64 * times;
        for u in c.uses() {
            self.occupy(u.ports, u.times as f64 * u.busy as f64 * times);
        }
    }
    pub fn merge(&mut self, o: &Pressure, times: f64) {
        self.slots += o.slots * times;
        for &(ports, work) in &o.groups[..o.count] {
            self.occupy(ports, work * times);
        }
    }
    fn occupy(&mut self, ports: u32, work: f64) {
        let groups = &mut self.groups[..self.count];
        if let Some(g) = groups.iter_mut().find(|g| g.0 == ports) {
            g.1 += work;
        } else if self.count < Pressure::GROUPS {
            self.groups[self.count] = (ports, work);
            self.count += 1;
        } else {
            let widest = groups.iter_mut().max_by_key(|g| (g.0 & ports).count_ones()).unwrap();
            *widest = (widest.0 | ports, widest.1 + work);
        }
    }

    pub fn cycles(&self, cpu: &Cpu) -> f64 {
        (self.slots / cpu.dispatch as f64).max(self.busiest())
    }
    pub fn busiest(&self) -> f64 {
        const UNIONS: usize = 256;
        let groups = &self.groups[..self.count];
        let mut unions: Vec<u32> = vec![];
        for g in groups {
            for i in 0..=unions.len() {
                let u = if i == 0 { g.0 } else { unions[i - 1] | g.0 };
                if unions.len() < UNIONS && !unions.contains(&u) {
                    unions.push(u);
                }
            }
        }
        let load = |u: u32| groups.iter().filter(|g| g.0 & !u == 0).map(|g| g.1).sum::<f64>() / u.count_ones() as f64;
        unions.into_iter().map(load).fold(0.0, f64::max)
    }
}
